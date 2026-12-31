module

public import HeunSpectralTrees.Selection.GlueModelPower
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Analyticity of the comparison coordinate along a seam
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open scoped Real ComplexConjugate

variable {k : ℕ} {L : ℝ}

theorem bothTips_off_real (hk : 2 ≤ k) (hl : 0 < L) (i : Bool) :
    (bothTips k L i).im ≠ 0 := by
  have h := congrArg Complex.im (wedgeTip_width hk L)
  simp only [Complex.sub_im,Complex.conj_im,Complex.mul_I_im,Complex.ofReal_re] at h
  cases i
  · change (wedgeTip k L).im ≠ 0
    linarith
  · change (conj (wedgeTip k L)).im ≠ 0
    rw [Complex.conj_im]
    linarith

theorem modelMap_on_line (hk : 2 ≤ k) (hl : 0 < L) (i : Bool) (s : ℝ) :
    AnalyticAt ℂ (modelMap k L i) (s:ℂ) ∧ modelMap k L i (s:ℂ) ≠ 0 := by
  let T := bothTips k L i
  have ht : T ≠ 0 := bothTips_ne hk hl i
  have he : 1 - (s:ℂ)/T ∈ Complex.slitPlane := by
    by_cases hh : s = 0
    · simp [hh]
    · right
      simp only [Complex.sub_im,Complex.one_im,Complex.div_im,Complex.ofReal_im,
        Complex.ofReal_re,zero_mul,zero_div,zero_sub,neg_neg]
      exact div_ne_zero
        (mul_ne_zero hh (bothTips_off_real hk hl i)) (mt Complex.normSq_eq_zero.mp ht)
  exact ⟨(analyticAt_const.sub (analyticAt_id.div analyticAt_const ht)).cpow analyticAt_const he,
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero he))⟩

end HeunSpectralTrees.Selection
