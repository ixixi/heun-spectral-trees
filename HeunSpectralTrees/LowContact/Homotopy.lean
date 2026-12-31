module
public import HeunSpectralTrees.LowContact.Bridge
import Mathlib.Tactic.Linarith

/-! # Equality of all moments for nearby lifted arcs over a common family -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology Interval

variable {ι : Type*} {L : Filter ι} {k : ℕ} {Q : ι → ℂ → ℂ} {D : ι → ℂ}
  {A B : ι → Arc} {a : Arc} {x : ℝ} {V : Set (ℂ × ℂ)} {d : ι → Patch}

def LocalCharts (k : ℕ) (L : Filter ι) (Q : ι → ℂ → ℂ) (D : ι → ℂ)
    (A B : ι → Arc) (a : Arc) (x : ℝ) :=
  ∃ (V : Set (ℂ × ℂ)) (d : ι → Patch), IsOpen V ∧
    (∀ᶠ i in L, Handles k (Q i) (D i) V (d i)) ∧
    (∀ᶠ t in 𝓝[unit] x, (a.z t,a.y t) ∈ V) ∧
    ∀ᶠ t : ι × ℝ in L ×ˢ 𝓝[unit] x, ((A t.1).z t.2,(A t.1).y t.2) ∈ V ∧
      ((B t.1).z t.2,(B t.1).y t.2) ∈ V

def RegularInterior (k : ℕ) (L : Filter ι) (Q : ι → ℂ → ℂ) (a : Arc) :=
  ∀ x ∈ core, a.y x ≠ 0 ∧ BaseNear L Q (a.z x) (a.y x ^ k)

theorem matching_at (hk : k ≠ 0) (hA : Follows k L Q D A a) (hB : Follows k L Q D B a)
    (hx : x ∈ unit) (hr : RegularInterior k L Q a)
    (ho : IsOpen V) (hv : (a.z x,a.y x) ∈ V)
    (hh : ∀ᶠ i in L, Handles k (Q i) (D i) V (d i)) :
    ∀ᶠ i in L, (d i).matches (A i) (B i) x (bridge k (Q i) (A i) (B i) x) := by
  by_cases h : x ∈ core
  · exact matching_interior hk hA hB h (hr x h).1 (hr x h).2 ho hv hh
  filter_upwards [hA.valid,hB.valid] with i ha hb
  rw [show bridge k (Q i) (A i) (B i) x = fun _ => 0 by ext n; simp [bridge,h] ]
  rcases hx.1.eq_or_lt with e|e
  · subst x
    exact Patch.same (ha.start.trans hb.start.symm) (ha.left.trans hb.left.symm)
  have e' : x=1 := hx.2.eq_or_lt.resolve_right fun g => h ⟨e,g⟩
  subst x
  exact Patch.same (ha.finish.trans hb.finish.symm) (ha.right.trans hb.right.symm)

theorem nearby (hk : k ≠ 0) (hA : Follows k L Q D A a) (hB : Follows k L Q D B a)
    (hr : RegularInterior k L Q a) (hc : ∀ x ∈ unit, LocalCharts k L Q D A B a x) :
    ∀ᶠ i in L, ∀ n, (A i).value n=(B i).value n := by
  let J i := bridge k (Q i) (A i) (B i)
  refine compare_arcs hA.valid hB.valid J (by simp [J,bridge,core]) (by simp [J,bridge,core]) ?_
  intro x hx
  obtain ⟨V,d,ho,hh,hs,hg⟩ := hc x hx
  obtain ⟨p,hp,q,hq,h⟩ := eventually_prod_iff.mp hg
  have h₀ := matching_at hk hA hB hx hr ho (hs.self_of_nhdsWithin hx) hh
  filter_upwards [hs,segment_inside hx (U := {t | q t}) hq] with y hy hy'
  have h₁ := matching_at hk hA hB hy'.1 hr ho hy hh
  filter_upwards [hA.valid,hB.valid,h₀,h₁,hp,hh] with i ha hb hj hj' hi he
  have hU : uIcc x y ⊆ unit := uIcc_subset_Icc hx hy'.1
  exact ⟨d i,fun t ht => he _ _ (h hi (hy'.2 ht)).1 (ha.node (hU ht)),
    fun t ht => he _ _ (h hi (hy'.2 ht)).2 (hb.node (hU ht)),hj,hj'⟩

end HeunSpectralTrees.LowContact.Motion
