module

public import HeunSpectralTrees.Selection.SlopeLog
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A smooth logarithmic kernel and its complex gradient
-/

@[expose] public noncomputable section

open Complex
open scoped ComplexConjugate

namespace HeunSpectralTrees.Selection

def regSquare (δ : ℝ) (z : ℂ) : ℝ := normSq z + δ
def regPotential (δ : ℝ) (z : ℂ) : ℝ := (2:ℝ)⁻¹ * Real.log (regSquare δ z)
def regField (δ : ℝ) (z : ℂ) : ℂ := (regSquare δ z)⁻¹ • conj z

variable {δ : ℝ}

theorem regSquare_pos (hδ : 0 < δ) (z : ℂ) : 0 < regSquare δ z :=
  add_pos_of_nonneg_of_pos (normSq_nonneg _) hδ

theorem regSquare_contDiff (δ : ℝ) : ContDiff ℝ 1 (regSquare δ) := by
  show ContDiff ℝ 1 (fun z ↦ normSq z + δ)
  simp only [normSq_apply]
  exact ((reCLM.contDiff.mul reCLM.contDiff).add
    (imCLM.contDiff.mul imCLM.contDiff)).add contDiff_const

theorem regSquare_derivative (δ : ℝ) (z v : ℂ) :
    fderiv ℝ (regSquare δ) z v = 2 * (z.re*v.re + z.im*v.im) := by
  have h := (((reCLM.hasFDerivAt (x := z)).fun_mul reCLM.hasFDerivAt).add
    (imCLM.hasFDerivAt.fun_mul imCLM.hasFDerivAt)).add_const δ
  simp only [Pi.add_def, reCLM_apply, imCLM_apply] at h
  unfold regSquare
  simp only [normSq_apply]
  rw [h.fderiv]
  simp only [add_apply,smul_apply, reCLM_apply,imCLM_apply,smul_eq_mul]
  ring

theorem regPotential_contDiff (hδ : 0 < δ) : ContDiff ℝ 1 (regPotential δ) :=
  contDiff_const.mul ((regSquare_contDiff δ).log (fun z ↦ (regSquare_pos hδ z).ne'))

theorem regField_contDiff (hδ : 0 < δ) : ContDiff ℝ 1 (regField δ) :=
  ((regSquare_contDiff δ).inv (fun z ↦ (regSquare_pos hδ z).ne')).smul conjCLE.contDiff

theorem regPotential_derivative (hδ : 0 < δ) (z v : ℂ) :
    fderiv ℝ (regPotential δ) z v = (regField δ z * v).re := by
  have h₀ := ((regSquare_contDiff δ).differentiable one_ne_zero z).hasFDerivAt
  have hd := (h₀.log (regSquare_pos hδ z).ne').const_mul ((2:ℝ)⁻¹)
  unfold regPotential
  rw [hd.fderiv]
  simp only [smul_apply, smul_eq_mul, regSquare_derivative,regField,smul_mul_assoc,
    smul_re,mul_re,conj_re,conj_im]
  ring

theorem regField_derivative (hδ : 0 < δ) (z v : ℂ) :
    fderiv ℝ (regField δ) z v =
      (regSquare δ z)⁻¹ • conj v +
      (-((regSquare δ z)^2)⁻¹ * (2 * (z.re*v.re + z.im*v.im))) • conj z := by
  have h₀ := ((regSquare_contDiff δ).differentiable one_ne_zero z).hasFDerivAt
  have hd := ((hasDerivAt_inv (regSquare_pos hδ z).ne').comp_hasFDerivAt z h₀).fun_smul
    conjCLE.hasFDerivAt
  simp only [Function.comp_apply,conjCLE_apply] at hd
  unfold regField
  rw [hd.fderiv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    smul_eq_mul,regSquare_derivative,ContinuousLinearEquiv.coe_coe,conjCLE_apply]

theorem regField_barDiff (hδ : 0 < δ) (z : ℂ) :
    barDiff (regField δ) z 1 = ((2*δ/(regSquare δ z)^2 : ℝ) : ℂ) := by
  have hp := regSquare_pos hδ z
  rw [barDiff, mul_one, regField_derivative hδ, regField_derivative hδ]
  apply Complex.ext <;> simp only [add_re, add_im, mul_re,mul_im,smul_re,smul_im,smul_eq_mul,
    conj_re,conj_im,one_re,one_im,I_re,I_im,ofReal_re,ofReal_im] <;>
    field_simp <;> simp only [regSquare,normSq_apply] <;> ring

end HeunSpectralTrees.Selection
