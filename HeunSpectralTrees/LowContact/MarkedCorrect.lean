module
public import HeunSpectralTrees.LowContact.MarkedCompensation
import Mathlib.Tactic.Linarith

/-! # Transport of all polynomial moments across interior poles -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology Interval
namespace Broken

variable {ι : Type*} {L : Filter ι} {k : ℕ} {Q G : ι → ℂ → ℂ} {D E : ι → ℂ}
  {A B : ι → Arc} {a : Arc} {x : ℝ} {p v : ℂ} {V : Set (ℂ × ℂ)} {d : ι → Patch} {S : Set ℝ}


variable {X : ι → Fin (k+1) → ℂ} {u : Fin (k+1) → ℂ} {j : Fin (k+1)}

theorem correct (hk : 2 ≤ k) (hX : Tendsto X L (𝓝 u))
    (hu : ∀ i, u i ≠ 0) (hi : Function.Injective u)
    (ha : Track k (ratio u) (u j) S a) (hs : Clear S a)
    (hA : Follows k L (fun i => ratio (X i)) D A a S)
    (hB : Follows k L (fun i => ratio (X i)) D B a S)
    (hx : x ∈ unit) :
    ∃ d : ι → Patch, (x ∉ S → ∀ᶠ i in L, ∀ n,
      gap (d i) (A i) (B i) x n=corrected k (ratio (X i)) (A i) (B i) x n) ∧
      ∀ᶠ y in 𝓝[unit] x, y ∉ S → ∀ᶠ i in L, ∀ n,
        gap (d i) (A i) (B i) x n=corrected k (ratio (X i)) (A i) (B i) y n := by
  have hn : k ≠ 0 := by omega
  obtain ⟨l,he,V,d,ho,hh,hv,hg⟩ := choose_slot hk hX hu hi ha hs hA hB hx
  have h₀ (z : ℝ) (hz : z ∈ unit) (hm : z ∉ S) (hz' : (a.z z,a.y z) ∈ V) :=
    matching_interior hn hA hB (hs.inside hz hm) hm
      (base_near hX ha (hs.inside hz hm) hm).2.1
      (base_near hX ha (hs.inside hz hm) hm).2.2 ho hz' hh
  refine ⟨d,fun e => (h₀ x hx e (hv.self_of_nhdsWithin hx)).mono fun _ h => gap_eq h,?_⟩
  have h₁ := near_node hn hX hA hx he
  have h₂ := near_node hn hX hB hx he
  obtain ⟨p,hp,q,hq,h⟩ := eventually_prod_iff.mp (hg.and (h₁.and h₂))
  filter_upwards [hv,segment_inside hx (U := {t | q t}) hq] with y hy h' hm
  filter_upwards [h₀ y h'.1 hm hy,hA.valid,hB.valid,hp,hh] with i hi ha' hb' hi' hi'' n
  have h₃ t ht := h hi' (show q t from h'.2 ht)
  refine Eq.trans ?_ (gap_eq hi n)
  obtain ⟨U,hu',ha'⟩ := ha'
  obtain ⟨V,hv',hb'⟩ := hb'
  exact gap_grid (hu'.union hv') (ha'.enlarge subset_union_left) (hb'.enlarge subset_union_right) hx h'.1
    (fun t ht => hi'' _ _ (h₃ t ht).1.1 (h₃ t ht).2.1)
    (fun t ht => hi'' _ _ (h₃ t ht).1.2 (h₃ t ht).2.2) n


end Broken
end HeunSpectralTrees.LowContact.Motion
