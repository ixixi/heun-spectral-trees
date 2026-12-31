module

public import HeunSpectralTrees.Selection.ChartKernel
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Ring

/-!
# Transformation of regularized fields by holomorphic charts
-/

@[expose] public noncomputable section

open Complex
open scoped ComplexConjugate

namespace HeunSpectralTrees.Selection

variable {w : ℂ → ℂ} {z : ℂ} {δ : ℝ}

def chartField (δ : ℝ) (w : ℂ → ℂ) (z : ℂ) := deriv w z * regField δ (w z)

def chartPotential (δ : ℝ) (w : ℂ → ℂ) (z : ℂ) := regPotential δ (w z)

theorem chartField_contDiffAt (hδ : 0 < δ) (hw : AnalyticAt ℂ w z) :
    ContDiffAt ℝ 1 (chartField δ w) z := by
  have h₀ : ContDiffAt ℝ 1 w z := (hw.contDiffAt (n := 1)).restrict_scalars ℝ
  have h₁ : ContDiffAt ℝ 1 (deriv w) z := (hw.deriv.contDiffAt (n := 1)).restrict_scalars ℝ
  exact h₁.mul ((regField_contDiff hδ).contDiffAt.comp z h₀)

theorem chartPotential_contDiffAt (hδ : 0 < δ) (hw : AnalyticAt ℂ w z) :
    ContDiffAt ℝ 1 (chartPotential δ w) z :=
  (regPotential_contDiff hδ).contDiffAt.comp z ((hw.contDiffAt (n := 1)).restrict_scalars ℝ)

theorem chartPotential_derivative (hδ : 0 < δ) (hw : AnalyticAt ℂ w z) (v : ℂ) :
    fderiv ℝ (chartPotential δ w) z v = (chartField δ w z * v).re := by
  have h := ((regPotential_contDiff hδ).differentiable one_ne_zero (w z)).hasFDerivAt.comp
    z hw.differentiableAt.hasDerivAt.complexToReal_fderiv
  have he : fderiv ℝ (chartPotential δ w) z =
      (fderiv ℝ (regPotential δ) (w z)).comp (deriv w z • (1:ℂ →L[ℝ] ℂ)) := h.fderiv
  rw [he,ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul,
    one_apply_eq_self,regPotential_derivative hδ,chartField]
  congr 1
  ring

theorem chartField_derivative (hδ : 0 < δ) (hw : AnalyticAt ℂ w z) (v : ℂ) :
    fderiv ℝ (chartField δ w) z v =
      deriv w z * fderiv ℝ (regField δ) (w z) (deriv w z*v) +
        regField δ (w z) * (deriv (deriv w) z * v) := by
  have h₀ := ((regField_contDiff hδ).differentiable one_ne_zero (w z)).hasFDerivAt.comp
    z hw.differentiableAt.hasDerivAt.complexToReal_fderiv
  have hd := hw.deriv.differentiableAt.hasDerivAt.complexToReal_fderiv.fun_mul h₀
  simp only [Function.comp_apply] at hd
  unfold chartField
  rw [hd.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    one_apply_eq_self]

theorem chartField_barDiff (hδ : 0 < δ) (hw : AnalyticAt ℂ w z) :
    barDiff (chartField δ w) z 1 = ((normSq (deriv w z) * (2*δ/(regSquare δ (w z))^2) : ℝ) : ℂ) := by
  rw [ofReal_mul,← mul_conj, ← regField_barDiff hδ,mul_assoc,← barDiff_direction]
  rw [barDiff,barDiff,mul_one,chartField_derivative hδ hw,chartField_derivative hδ hw,
    mul_one,mul_one,mul_comm (deriv w z) I]
  ring_nf
  rw [I_sq]
  ring

end HeunSpectralTrees.Selection
