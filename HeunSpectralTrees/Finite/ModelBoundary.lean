module

public import HeunSpectralTrees.Finite.ModelBasic

@[expose] public section

/-! # Identification on the common edges -/

namespace HeunSpectralTrees.Finite.Model

open Set Complex Selection
open scoped Real ComplexConjugate

noncomputable section

variable {k : ℕ} {L : ℝ} {w : ℂ} (hk : 2 ≤ k) (hl : 0 < L)

include hk hl

theorem same_edge (h : w ∈ closure (modelHalf k L false))
    (he : (modelMap k L false w).im = 0) :
    modelMap k L false w = modelMap k L true (conj w) := by
  rw [reflect_map hk hl h]
  exact Complex.ext rfl (by simp [he])

theorem along_edge {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    modelMap k L false ((t:ℂ)*bothTips k L false) =
      modelMap k L true ((t:ℂ)*bothTips k L true) := by
  change modelMap k L false ((t:ℂ)*wedgeTip k L) = modelMap k L true ((t:ℂ)*conj (wedgeTip k L))
  rw [show (t:ℂ)*conj (wedgeTip k L) = conj ((t:ℂ)*wedgeTip k L) by simp]
  apply same_edge hk hl
  · rw [half_eq hk hl]
    simpa [LowContact.Hull.grid,bothTips] using LowContact.Hull.grid_closed
      (tip_pos hk hl).ne' (le_refl 0) ht
  rw [upper_def,mul_div_cancel_right₀ _ (tip_ne hk hl),cpow_ofReal_im,
    ← ofReal_one,← ofReal_sub,arg_ofReal_of_nonneg (sub_nonneg.mpr ht.2)]
  simp

theorem along_roof {s : ℝ} (hs : 0 ≤ s) :
    modelMap k L false (bothTips k L false+s) =
      modelMap k L true (bothTips k L true+s) := by
  let T := wedgeTip k L
  let z := 1-(T+s)/T
  change modelMap k L false (T+s) = modelMap k L true (conj T+s)
  rw [show conj T+s = conj (T+s) by simp]
  have hw : T+s ∈ closure (modelHalf k L false) := (model_roof hk hl false _ hs).1
  apply same_edge hk hl hw
  change (z^(exponent k:ℂ)).im = _
  rw [cpow_ofReal_im]
  by_cases hz : z = 0
  · simp [hz]
  have hn : T ≠ 0 := tip_ne hk hl
  have he : (T*z).im = 0 := by
    rw [show T*z = -(s:ℂ) by unfold z; rw [mul_sub,mul_one,mul_div_cancel₀ _ hn];ring]
    simp
  have hi : 0 ≤ z.im := (closed_cone hk hl hw).1
  have hh : z.arg = π - T.arg := by
    refine le_antisymm ((cone_iff (tip_pos hk hl) hi).mp he.ge) ?_
    by_contra! h
    have ha : 0 < T.arg := arg_pos (tip_pos hk hl)
    rw [mul_height] at he
    exact (mul_pos (mul_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr hz))
      (Real.sin_pos_of_pos_of_lt_pi (add_pos_of_pos_of_nonneg ha (arg_nonneg_iff.mpr hi))
      (by linarith))).ne he.symm
  rw [hh,show T.arg = π/k from tip_arg hk hl,aperture hk,Real.sin_pi,mul_zero]

end
end HeunSpectralTrees.Finite.Model
