module

public import HeunSpectralTrees.Geometry.OrbitDeriv
public import HeunSpectralTrees.Geometry.Antipodal
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Holomorphic primitives of the weighted dilation field -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open Real

def dilation (p : AnnularPair) (z : ℂ) : AnnularPair :=
  (Complex.exp z*p.1,Complex.exp (-z)*p.2)

def weightedDilation (α : ℝ) (f : AnnularPair → ℂ) (p : AnnularPair) (z : ℂ) : ℂ :=
  Complex.exp (α*z) * f (dilation p z)

def angularRate : ℂ := (↑(2*π:ℝ):ℂ)*Complex.I

theorem angularRate_ne : angularRate ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) Real.pi_pos).ne') Complex.I_ne_zero

theorem dilation_zero (p : AnnularPair) : dilation p 0 = p := by simp [dilation]

theorem dilation_rotation (α : ℝ) (f : AnnularPair → ℂ) (p : AnnularPair) (s : ℝ) :
    weightedDilation α f p (angularRate*s) = angularOrbit α f p s := by
  have he : dilation p (angularRate*s) = rotatePair p s := by
    unfold dilation rotatePair phase angularRate
    simp only [Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_ofNat]
    congr 3 <;> ring
  rw [weightedDilation,angularOrbit,he,phase,Complex.ofReal_mul,Complex.ofReal_mul (2*π) s]
  congr 2
  unfold angularRate
  ring

variable {f : AnnularPair → ℂ} {p : AnnularPair} {α : ℝ} {c : ℂ}

theorem analytic_dilation (p : AnnularPair) : AnalyticAt ℂ (dilation p) 0 :=
  (analyticAt_id.cexp'.mul analyticAt_const).prod (analyticAt_id.neg.cexp'.mul analyticAt_const)

theorem weightedDilation_deriv (hf : AnalyticAt ℂ f p)
    (h : HasDerivAt (angularOrbit α f p) (angularRate*c) 0) :
    HasDerivAt (weightedDilation α f p) c 0 := by
  have hf' : AnalyticAt ℂ f (dilation p 0) := by rwa [dilation_zero]
  have ha : AnalyticAt ℂ (weightedDilation α f p) 0 :=
    (analyticAt_const.mul analyticAt_id).cexp'.mul (hf'.comp (analytic_dilation p))
  have hd := ha.differentiableAt.hasDerivAt
  have h₁ := (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).const_mul angularRate
  have h₂ := hd.comp_of_eq (0:ℝ) h₁ (by simp)
  have h₃ : (weightedDilation α f p ∘ fun x : ℝ => angularRate * x) = angularOrbit α f p :=
    funext (dilation_rotation _ _ _)
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one,h₃] at h₂
  have he := h₂.unique h
  rw [mul_comm angularRate] at he
  rwa [mul_right_cancel₀ angularRate_ne he] at hd

theorem nonresonant (hα : 0 < α) (hα' : α < 1) : phase (α*(2*π)) - 1 ≠ 0 := by
  have hp : 0 < 2*π := by positivity
  apply sub_ne_zero.mpr
  intro he
  have h : α*(2*π) = 0 := by
    refine Circle.exp_injOn_Ico (show 2*π-0 ≤ 2*π by simp)
      ⟨(mul_pos hα hp).le,mul_lt_of_lt_one_left hp hα'⟩ ⟨le_rfl,hp⟩ ?_
    exact Subtype.ext (he.trans (by simp))
  exact (mul_pos hα hp).ne' h

end HeunSpectralTrees.Geometry
