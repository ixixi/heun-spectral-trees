module

public import HeunSpectralTrees.Geometry.AnnularSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Primitives in the logarithm of the outer coordinate -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {f V R : AnnularPair → ℂ} {α : ℝ} {b z : ℂ}

def annularPoint (b z : ℂ) : AnnularPair := (Complex.exp z,b*Complex.exp (-z))

def annularValue (α : ℝ) (V R : AnnularPair → ℂ) (b z : ℂ) : ℂ :=
  Complex.exp (α*z) * (V (annularPoint b z) + z*R (annularPoint b z))

def annularResidue (α : ℝ) (R : AnnularPair → ℂ) (b z : ℂ) : ℂ :=
  Complex.exp (α*z) * R (annularPoint b z)

theorem annularPoint_add (b z u : ℂ) :
    annularPoint b (u+z) = dilation (annularPoint b z) u := by
  simp only [annularPoint,dilation,neg_add,Complex.exp_add]
  congr 1
  ring

theorem annularPoint_zero (b : ℂ) : annularPoint b 0 = (1,b) := by
  simp [annularPoint]

theorem annularValue_add (α : ℝ) (V R : AnnularPair → ℂ) (b z : ℂ) :
    (fun u => annularValue α V R b (u+z)) = fun u =>
      Complex.exp (α*z)*(weightedDilation α V (annularPoint b z) u +
        (u+z)*weightedDilation α R (annularPoint b z) u) := by
  funext u
  rw [annularValue,annularPoint_add,weightedDilation,weightedDilation,mul_add (α:ℂ) u z,Complex.exp_add]
  ring

theorem annularResidue_add (α : ℝ) (R : AnnularPair → ℂ) (b z : ℂ) :
    (fun u => annularResidue α R b (u+z)) = fun u =>
      Complex.exp (α*z)*weightedDilation α R (annularPoint b z) u := by
  funext u
  rw [annularResidue,annularPoint_add,weightedDilation,mul_add (α:ℂ) u z,Complex.exp_add]
  ring

theorem annularValue_deriv (h : SolvesDilation α f V R (annularPoint b z)) :
    HasDerivAt (annularValue α V R b) (Complex.exp (α*z)*f (annularPoint b z)) z := by
  have hd := (h.1.fun_add (((hasDerivAt_id' (0:ℂ)).add_const z).fun_mul h.2)).const_mul
    (Complex.exp (α*z))
  rw [← annularValue_add] at hd
  have he : weightedDilation α R (annularPoint b z) 0 = R (annularPoint b z) := by
    simp [weightedDilation,dilation_zero]
  rw [he,mul_zero,add_zero,one_mul,sub_add_cancel] at hd
  have hh := hd.comp_of_eq z ((hasDerivAt_id' z).sub_const z) (sub_self z).symm
  simpa only [Function.comp_def,sub_add_cancel,mul_one] using! hh

theorem annularResidue_deriv (h : SolvesDilation α f V R (annularPoint b z)) :
    HasDerivAt (annularResidue α R b) 0 z := by
  have hd := h.2.const_mul (Complex.exp (α*z))
  rw [← annularResidue_add,mul_zero] at hd
  have hh := hd.comp_of_eq z ((hasDerivAt_id' z).sub_const z) (sub_self z).symm
  simpa only [Function.comp_def,sub_add_cancel,mul_one] using! hh

end HeunSpectralTrees.Geometry
