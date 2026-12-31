module

public import HeunSpectralTrees.Main.RayDistribution
import Mathlib.Tactic.Ring

/-! # Wirtinger rules for the connection weight -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Complex
open scoped ComplexConjugate

variable {φ ψ : ℂ → ℂ} {z : ℂ}

theorem hol_mul (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) :
    holTest (fun w => φ w * ψ w) z = holTest φ z * ψ z + φ z * holTest ψ z := by
  have h := hφ.hasFDerivAt.fun_mul hψ.hasFDerivAt
  simp only [holTest,h.fderiv,add_apply,smul_apply,
    smul_eq_mul]
  ring

theorem hol_derivative {v : ℂ} (hφ : HasDerivAt φ v z) :
    holTest φ z = 2*v := by
  have h := hφ.hasFDerivAt.restrictScalars ℝ
  rw [holTest,h.fderiv]
  change (1:ℂ) * v - I * (I * v) = 2 * v
  rw [← mul_assoc,I_mul_I]
  ring

theorem hol_conjugate (hφ : DifferentiableAt ℂ φ z) :
    holTest (fun w => conj (φ w)) z = 0 := by
  have h := conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
    (hφ.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have h' : fderiv ℝ (fun w => conj (φ w)) z = _ := h.fderiv
  rw [holTest,h']
  change conj ((1:ℂ)*deriv φ z) - I * conj (I*deriv φ z) = 0
  rw [map_mul _ I,conj_I,one_mul]
  ring_nf
  rw [I_sq]
  ring

theorem hol_congr (he : φ =ᶠ[𝓝 z] ψ) : holTest φ z = holTest ψ z := by
  rw [holTest,holTest,he.fderiv_eq]

end HeunSpectralTrees.Energy
