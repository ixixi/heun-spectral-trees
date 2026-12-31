module

public import HeunSpectralTrees.Geometry.AnnularSolution
public import HeunSpectralTrees.Geometry.InnerExpansion
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The leading part of the annular primitive on the vertical axis -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {α : ℝ} {B : ℂ → ℂ} {r : ℂ} {p : AnnularPair}

def verticalMain (α : ℝ) (B : ℂ → ℂ) (p : AnnularPair) : ℂ :=
  (α:ℂ)⁻¹ + p.2*B p.2

def verticalResidue (r : ℂ) (p : AnnularPair) : ℂ := r*p.2

theorem vertical_solution (hα : 0 < α) (hr : ((α:ℂ)-1)*r = 0)
    (hB : AnalyticAt ℂ B p.2)
    (he : (1-(α:ℂ))*B p.2 + p.2*deriv B p.2 =
      -dslope (binomialRoot k) 0 p.2 + r) :
    SolvesDilation α (fun q => binomialRoot k q.2) (verticalMain α B) (verticalResidue r) p := by
  let v := fun z => (dilation p z).2
  have hv : HasDerivAt v (-p.2) 0 := by
    simpa only [v,dilation,Pi.neg_apply,neg_zero,Complex.exp_zero,mul_neg_one,neg_one_mul,one_mul] using!
      (((hasDerivAt_id' (0:ℂ)).neg.cexp).mul_const p.2)
  have h₀ : v 0 = p.2 := by simp [v,dilation_zero]
  have hu : HasDerivAt (fun z => Complex.exp ((α:ℂ)*z)) (α:ℂ) 0 := by
    simpa only [mul_zero,mul_one,Complex.exp_zero,one_mul] using!
      ((hasDerivAt_id' (0:ℂ)).const_mul (α:ℂ)).cexp
  have hw := hB.differentiableAt.hasDerivAt.comp_of_eq (0:ℂ) hv h₀.symm
  constructor
  · have h := hu.fun_mul ((hv.fun_mul hw).const_add (α:ℂ)⁻¹)
    have h₁ := dslope_zero_mul (binomialRoot k) p.2
    rw [binomialRoot_one] at h₁
    have ha := Complex.ofReal_ne_zero.mpr hα.ne'
    convert! h using 1
    rw [h₀,Function.comp_apply,h₀,mul_zero,Complex.exp_zero,one_mul,verticalResidue,mul_add,
      mul_inv_cancel₀ ha]
    linear_combination -h₁ + p.2 * he
  · have h := hu.fun_mul (hv.const_mul r)
    convert! h using 1
    rw [h₀,mul_zero,Complex.exp_zero,one_mul]
    linear_combination -p.2 * hr

theorem verticalMain_analytic (α : ℝ) (hB : AnalyticAt ℂ B 0) :
    AnalyticAt ℂ (verticalMain α B) 0 := by
  have hs := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0:AnnularPair)
  exact analyticAt_const.add (hs.mul (hB.comp (f := fun q : AnnularPair => q.2) hs))

theorem verticalResidue_analytic (r : ℂ) : AnalyticAt ℂ (verticalResidue r) 0 :=
  analyticAt_const.mul ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0:AnnularPair))

end HeunSpectralTrees.Geometry
