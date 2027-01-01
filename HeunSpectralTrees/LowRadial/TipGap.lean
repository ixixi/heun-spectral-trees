module

public import HeunSpectralTrees.LowRadial.Order
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

/-! # Positive projections exclude angular gaps of a half-turn -/

namespace HeunSpectralTrees.LowRadial
open Complex Set
open scoped Real RealInnerProductSpace ComplexConjugate
noncomputable section

variable {k : ℕ} {X Q : Fin (k+1) → ℂ}

def PositiveTips (X : Fin (k+1) → ℂ) :=
  ∀ n : ℂ, n ≠ 0 → ∃ j, 0 < ⟪n,X j⟫

theorem lower_lifts (hb : ∀ r, 0 ≤ gap Q r) : Monotone (fun r => (Q r).im) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro r
  have h := hb r.castSucc
  have he : r.castSucc+1 = r.succ := by
    apply Fin.ext
    rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last _)]
    rfl
  unfold gap at h
  rw [ite_eq_right (Fin.castSucc_lt_last _).ne,add_zero,he] at h
  exact sub_nonneg.mp h

theorem sine_nonpos (hb : ∀ r, 0 ≤ gap Q r) {m : Fin (k+1)} (hm : π ≤ gap Q m)
    (j : Fin (k+1)) : Real.sin ((Q j).im - (Q m).im) ≤ 0 := by
  have h := lower_lifts hb
  have last := hb (Fin.last k)
  unfold gap at last hm
  rw [Fin.last_add_one,ite_eq_left rfl] at last
  have h₀ : (Q 0).im ≤ (Q j).im := h (Fin.zero_le j)
  have h₁ : (Q j).im ≤ (Q (Fin.last k)).im := h j.le_last
  have h₂ : (Q 0).im ≤ (Q m).im := h (Fin.zero_le m)
  rcases le_or_gt j m with hj|hj
  · apply Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr (h hj))
    split_ifs at hm with he
    · rw [he,Fin.last_add_one] at hm
      rw [he]
      linarith
    have h₃ : (Q (m+1)).im ≤ (Q (Fin.last k)).im := h (m+1).le_last
    linarith
  · have he := hj.trans_le j.le_last
    rw [ite_eq_right he.ne] at hm
    have h₃ : (Q (m+1)).im ≤ (Q j).im := h
      (show m+1 ≤ j by rw [Fin.le_def,Fin.val_add_one_of_lt he];exact hj)
    rw [← Real.sin_sub_two_pi]
    apply Real.sin_nonpos_of_nonpos_of_neg_pi_le <;> linarith

theorem positive_gap (hp : PositiveTips X) (σ : Equiv.Perm (Fin (k+1)))
    (hx : ∀ j, exp (Q j) = X (σ j)) (hb : ∀ r, 0 ≤ gap Q r) (m : Fin (k+1)) :
    gap Q m < π := by
  by_contra! he
  have hn : exp (Q m) * I ≠ 0 := mul_ne_zero (exp_ne_zero _) I_ne_zero
  obtain ⟨l,hl⟩ := hp _ hn
  obtain ⟨j,rfl⟩ := σ.surjective l
  rw [Complex.inner,← hx,map_mul,conj_I,← exp_conj,← mul_assoc,← exp_add,
    mul_neg,neg_re,mul_I_re,neg_neg,exp_im,add_im,conj_im,← sub_eq_add_neg] at hl
  exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sine_nonpos hb he j)).not_gt hl

end
end HeunSpectralTrees.LowRadial
