module
public import HeunSpectralTrees.LowContact.Sheet
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Comparing lifted arcs by local primitives and short connectors -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology Interval

variable {a : Arc} {k : ℕ} {q : ℂ → ℂ} {b : ℂ} {n : ℕ}

def Patch.covers (d : Patch) (a : Arc) (S : Set ℝ) := ∀ t ∈ S, d.good (a.z t) (a.y t)

def Patch.eval (d : Patch) (F : ℂ → ℂ) (a : Arc) (x : ℝ) := F (d.w (a.z x) (a.y x))

theorem Patch.increment {d : Patch} {F : ℂ → ℂ}
    (hF : ∀ z ∈ d.U, HasDerivAt F (d.coeff n z) z)
    (h : Admissible k q b a) {x y : ℝ} (hx : x ∈ unit) (hy : y ∈ unit)
    (hc : d.covers a (uIcc x y)) :
    a.prefix n y-a.prefix n x=d.eval F a y-d.eval F a x := by
  have hi : uIcc x y ⊆ unit := uIcc_subset_Icc hx hy
  have hh : ∀ t ∈ uIcc x y, a.y t ≠ 0 → ContinuousWithinAt a.y (uIcc x y) t := by
    intro t ht hn
    obtain ⟨ht₁,ht₂⟩ := hi ht
    have hm : t ∈ core :=
      ⟨lt_of_le_of_ne ht₁ fun e => hn (e ▸ h.left),lt_of_le_of_ne ht₂ fun e => hn (e.symm ▸ h.right)⟩
    exact (h.lift.continuousAt (isOpen_Ioo.mem_nhds hm)).continuousWithinAt
  have hG : ContinuousOn F d.U := fun z hz => (hF z hz).continuousAt.continuousWithinAt
  refine h.increment n hx hy (F := d.eval F a) (hG.comp
    (d.continuous_coord (h.cont.mono hi) hh hc) fun t ht => d.maps _ _ (hc t ht)) ?_
  intro t ht
  have hm : t ∈ core := by
    constructor
    · exact lt_of_le_of_lt (le_min hx.1 hy.1) ht.1
    · exact lt_of_lt_of_le ht.2 (max_le hx.2 hy.2)
  exact d.pullback hF (h.deriv t hm) (h.lift.continuousAt (isOpen_Ioo.mem_nhds hm)) (h.nz t hm)
    (eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun i h' => hc i (Ioo_subset_Icc_self h'))

def Patch.matches (d : Patch) (a a' : Arc) (x : ℝ) (J : ℕ → ℂ) :=
  ∀ n : ℕ, ∀ F, (∀ z ∈ d.U, HasDerivAt F (d.coeff n z) z) →
    J n = d.eval F a x-d.eval F a' x

theorem Patch.same {d : Patch} {a' : Arc} {x : ℝ}
    (h₁ : a.z x=a'.z x) (h₂ : a.y x=a'.y x) :
    d.matches a a' x (fun _ => 0) := by
  intro n F _
  rw [eval,eval,h₁,h₂,sub_self]

variable {ι : Type*} {L : Filter ι} {A B : ι → Arc} {Q : ι → ℂ → ℂ} {D : ι → ℂ}

/-- On each short interval use a common primitive. At an internal subdivision
point the primitive difference equals the integral of the same connector on
both overlapping charts. -/
theorem compare_arcs (ha : ∀ᶠ i in L, Admissible k (Q i) (D i) (A i))
    (hb : ∀ᶠ i in L, Admissible k (Q i) (D i) (B i))
    (J : ι → ℝ → ℕ → ℂ) (h₀ : ∀ i n, J i 0 n=0) (h₁ : ∀ i n, J i 1 n=0)
    (hp : ∀ x ∈ unit, ∀ᶠ y in 𝓝[unit] x, ∀ᶠ i in L, ∃ d : Patch,
      d.covers (A i) (uIcc x y) ∧ d.covers (B i) (uIcc x y) ∧
      d.matches (A i) (B i) x (J i x) ∧ d.matches (A i) (B i) y (J i y)) :
    ∀ᶠ i in L, ∀ n, (A i).value n=(B i).value n := by
  let g (i : ι) (n : ℕ) (x : ℝ) := (A i).prefix n x - (B i).prefix n x - J i x n
  have hg : ∀ x ∈ unit, ∀ᶠ y in 𝓝[unit] x, ∀ᶠ i in L, ∀ n, g i n x=g i n y := by
    intro x hx
    filter_upwards [self_mem_nhdsWithin,hp x hx] with y hy he
    filter_upwards [ha,hb,he] with i hA hB hi
    obtain ⟨d,hc,hc',hJ,hJ'⟩ := hi
    intro n
    obtain ⟨F,hF⟩ := d.has_primitive n
    unfold g
    rw [hJ n F hF,hJ' n F hF]
    have e := Patch.increment hF hA hx hy hc
    have e' := Patch.increment hF hB hx hy hc'
    linear_combination -e + e'
  filter_upwards [propagate hg] with i hi
  intro n
  have e := hi n
  unfold g at e
  rw [Arc.full,Arc.full,h₀,h₁] at e
  simpa [Arc.prefix,sub_eq_zero] using e.symm

end HeunSpectralTrees.LowContact.Motion
