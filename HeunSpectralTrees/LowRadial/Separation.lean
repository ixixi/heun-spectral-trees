module
public import HeunSpectralTrees.LowRadial.Order
public import HeunSpectralTrees.LowRadial.Face
import Mathlib.Tactic.Linarith

/-! # Separation on the open strip and the finite set of boundary collisions -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowRadial
open Complex Real Set

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i j : Fin (k+1)}

theorem split_ne (hb : ∀ r, gap Q r ∈ Icc 0 π) (hi : 0 < gap Q i) (hj : 0 < gap Q j)
    {p q : Fin (k+1)} (hp : i < p ∧ p ≤ j) (hq : ¬ (i < q ∧ q ≤ j)) :
    Complex.exp (Q p) ≠ Complex.exp (Q q) := by
  have hl := lifts_mono hb
  have h₁ := strict_step hb hi hp.1
  by_cases h : q ≤ i
  · apply Ne.symm
    exact exp_ne_lift ((hl h).trans_lt h₁)
      ((hl hp.2).trans_lt ((before_end hb hj).trans_le
        (add_le_add_left (hl (Fin.zero_le q)) _)))
  · have he : j < q := lt_of_not_ge fun h' => hq ⟨lt_of_not_ge h,h'⟩
    exact exp_ne_lift ((hl hp.2).trans_lt (strict_step hb hj he))
      (((hl q.le_last).trans (full_turn hb)).trans_lt
        (add_lt_add_left ((hl (Fin.zero_le i)).trans_lt h₁) _))

theorem distinct_of_split (hQ : Good Q) {ζ : ℂ}
    (h : ∀ p q : Fin (k+1), i < p ∧ p ≤ j → ¬ (i < q ∧ q ≤ j) →
      Complex.exp (slide Q i j ζ p) ≠ Complex.exp (slide Q i j ζ q)) :
    Function.Injective (fun p => Complex.exp (slide Q i j ζ p)) := by
  intro p q he
  by_cases hp : i < p ∧ p ≤ j
  · by_cases hq : i < q ∧ q ≤ j
    · simp only [slide,ite_eq_left hp,ite_eq_left hq,Complex.exp_add] at he
      exact hQ.distinct (mul_right_cancel₀ (Complex.exp_ne_zero _) he)
    · exact (h p q hp hq he).elim
  · by_cases hq : i < q ∧ q ≤ j
    · exact (h q p hq hp he.symm).elim
    · simp only [slide,ite_eq_right hp,ite_eq_right hq,add_zero] at he
      exact hQ.distinct he

theorem good_inside (hQ : Good Q) (h : i < j) {ζ : ℂ}
    (hz : ζ ∈ strip (lower Q i j) (upper Q i j)) : Good (slide Q i j ζ) := by
  have hb := slide_bounds hQ h (ζ := ζ) ⟨hz.1.le,hz.2.le⟩
  obtain ⟨h₁,h₂⟩ := open_gaps h hz
  exact ⟨hb,distinct_of_split hQ (fun _ _ => split_ne hb (free_iff.mp h₁).1 (free_iff.mp h₂).1)⟩

open scoped Classical in
def exceptions (Q : Fin (k+1) → ℂ) (a b : ℝ) : Finset ℂ :=
  (Finset.univ : Finset (Fin (k+1) × Fin (k+1))).biUnion (fun x =>
    {⟨(Q x.2).re-(Q x.1).re,a⟩,⟨(Q x.2).re-(Q x.1).re,b⟩})

theorem good_edge (hQ : Good Q) (h : i < j) (hi : i ∈ free Q) (hj : j ∈ free Q)
    {ζ : ℂ} (hz : edge (lower Q i j) (upper Q i j) ζ)
    (he : ζ ∉ exceptions Q (lower Q i j) (upper Q i j)) : Good (slide Q i j ζ) := by
  have hor := origin_strip hi hj
  have hz' : ζ.im ∈ Icc (lower Q i j) (upper Q i j) := by
    rcases hz with h₁|h₂
    · rw [h₁]; exact left_mem_Icc.mpr (hor.1.trans hor.2).le
    · rw [h₂]; exact right_mem_Icc.mpr (hor.1.trans hor.2).le
  refine ⟨slide_bounds hQ h hz',distinct_of_split hQ ?_⟩
  intro p q hp hq e
  have he' := congrArg norm e
  simp only [Complex.norm_exp,Real.exp_injective.eq_iff,slide,ite_eq_left hp,ite_eq_right hq,
    add_zero,add_re] at he'
  exact he (Finset.mem_biUnion.mpr ⟨(p,q),Finset.mem_univ _, by
    rw [Finset.mem_insert,Finset.mem_singleton]
    exact hz.imp (fun ha => Complex.ext (by dsimp; linarith) ha)
      (fun hb => Complex.ext (by dsimp; linarith) hb)⟩)

end HeunSpectralTrees.LowRadial
