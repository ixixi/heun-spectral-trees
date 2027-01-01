module

public import HeunSpectralTrees.Spatial.CircleLaws
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

/-! # Parseval for the angular average at period 2π -/

namespace HeunSpectralTrees.Spatial.Circle

open MeasureTheory Real Set AddCircle
open scoped ComplexConjugate

noncomputable section

local instance period : Fact (0 < 2*π) := ⟨period_pos⟩

theorem fourier_angle (θ : ℝ) (n : ℤ) :
    fourier n (θ : AddCircle (2*π)) = Complex.exp (Complex.I * (n:ℂ) * θ) := by
  rw [fourier_coe_apply,Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 1
  have h : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp

theorem coeff_eq (f : ℝ → ℂ) (n : ℤ) :
    coeff f n = fourierCoeffOn period_pos f (-n) := by
  rw [fourierCoeffOn_eq_integral,sub_zero,one_div,neg_neg,coeff_length]
  simp only [fourier_angle,smul_eq_mul,mul_comm (Complex.exp _)]

theorem lift_eq (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeff (liftIoc (2*π) 0 f) (-n) = coeff f n := by
  rw [fourierCoeff_liftIoc_eq,coeff_eq]
  simp only [zero_add]

theorem parseval_sq {f : ℝ → ℂ} (hf : Regular f) :
    HasSum (fun n => ‖coeff f n‖^2) (∫ w in (0:ℝ)..1, ‖f (2*π*w)‖^2) := by
  have h := (Equiv.neg ℤ).hasSum_iff.mpr (hasSum_sq_fourierCoeffOn period_pos hf)
  simp only [Function.comp_def,Equiv.neg_apply,sub_zero,← coeff_eq] at h
  rw [rescale (fun θ => ‖f θ‖^2)]
  exact h

theorem parseval {f g : ℝ → ℂ} (hf : Regular f) (hg : Regular g) :
    HasSum (fun n => conj (coeff f n)*coeff g n)
      (∫ w in (0:ℝ)..1, conj (f (2*π*w))*g (2*π*w)) := by
  have h₁ : MemLp f 2 (volume.restrict (Ioc 0 (0+2*π))) := by simpa [Regular] using hf
  have h₂ : MemLp g 2 (volume.restrict (Ioc 0 (0+2*π))) := by simpa [Regular] using hg
  have hF := h₁.memLp_liftIoc.haarAddCircle
  have hG := h₂.memLp_liftIoc.haarAddCircle
  have h := lp.hasSum_inner (𝕜 := ℂ) (fourierBasis.repr hF.toLp) (fourierBasis.repr hG.toLp)
  rw [LinearIsometryEquiv.inner_map_map,L2.inner_def] at h
  have hr := (Equiv.neg ℤ).hasSum_iff.mpr h
  simp only [Function.comp_def,Equiv.neg_apply,RCLike.inner_apply',fourierBasis_repr,
    fourierCoeff_congr_ae hF.coeFn_toLp,fourierCoeff_congr_ae hG.coeFn_toLp,lift_eq] at hr
  rw [rescale (fun θ => conj (f θ)*g θ)]
  convert hr using 1
  nth_rw 2 [← zero_add (2*π)]
  rw [← AddCircle.integral_liftIoc_eq_intervalIntegral, ← AddCircle.integral_haarAddCircle]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp,hG.coeFn_toLp] with t ht hu
  rw [ht,hu]
  rfl

end
end HeunSpectralTrees.Spatial.Circle
