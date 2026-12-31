module

public import HeunSpectralTrees.Geometry.Phase
public import HeunSpectralTrees.Geometry.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Holomorphic means under opposite rotations of two variables -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open Real
abbrev AnnularPair := ℂ × ℂ

def rotatePair (p : AnnularPair) (s : ℝ) : AnnularPair :=
  (phase (2*π*s)*p.1,phase (-(2*π*s))*p.2)

def angularOrbit (α : ℝ) (f : AnnularPair → ℂ) (p : AnnularPair) (s : ℝ) :=
  phase (α*(2*π*s)) * f (rotatePair p s)

def angularMean (α : ℝ) (f : AnnularPair → ℂ) (p : AnnularPair) :=
  ∫ s in (0:ℝ)..1, angularOrbit α f p s

def angularMoment (α : ℝ) (f : AnnularPair → ℂ) (p : AnnularPair) :=
  ∫ s in (0:ℝ)..1, (s:ℂ)*angularOrbit α f p s

variable {f : AnnularPair → ℂ}

theorem rotatePair_norm (p : AnnularPair) (s : ℝ) :
    ‖rotatePair p s‖ = ‖p‖ := by
  simp only [rotatePair,Prod.norm_def,norm_mul,phase_one,one_mul]

theorem continuous_rotatePair (p : AnnularPair) : Continuous (rotatePair p) := by
  unfold rotatePair
  exact ((continuous_phase.comp (by fun_prop)).mul continuous_const).prodMk
    ((continuous_phase.comp (by fun_prop)).mul continuous_const)

theorem analytic_rotated_mean (hf : AnalyticAt ℂ f 0)
    {w : ℝ → ℂ} (hw : Continuous w) (hn : ∀ s ∈ Icc (0:ℝ) 1, ‖w s‖ ≤ 1) :
    AnalyticAt ℂ (fun p => ∫ s in (0:ℝ)..1, w s*f (rotatePair p s)) 0 := by
  let U := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (0 : AnnularPair →L[ℂ] ℂ)
  let V := (0 : AnnularPair →L[ℂ] ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)
  let L := fun s : ℝ => phase (2*π*s) • U + phase (-(2*π*s)) • V
  have hL : Continuous L := ((continuous_phase.comp (by fun_prop)).smul continuous_const).add
    ((continuous_phase.comp (by fun_prop)).smul continuous_const)
  have h (s : ℝ) (p : AnnularPair) : L s p = rotatePair p s := by
    ext <;> simp [L,U,V,rotatePair]
  have h₁ (s : ℝ) (_ : s ∈ Icc 0 1) : ‖L s‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    rw [h,rotatePair_norm,one_mul]
  have he := analytic_average hf hL h₁ (fun _ => map_zero _) hw hn
  simpa only [h] using! he

theorem analytic_angularMean (hf : AnalyticAt ℂ f 0) (α : ℝ) :
    AnalyticAt ℂ (angularMean α f) 0 :=
  analytic_rotated_mean hf (w := fun s => phase (α*(2*π*s)))
    (continuous_phase.comp (by fun_prop)) (fun _ _ => (phase_one _).le)

theorem analytic_angularMoment (hf : AnalyticAt ℂ f 0) (α : ℝ) :
    AnalyticAt ℂ (angularMoment α f) 0 := by
  have h := analytic_rotated_mean hf (w := fun s => (s:ℂ)*phase (α*(2*π*s)))
    (Complex.continuous_ofReal.mul (continuous_phase.comp (by fun_prop))) (by
      intro s hs
      rw [norm_mul,phase_one,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact hs.2)
  unfold angularMoment angularOrbit
  simpa only [mul_assoc] using! h

end HeunSpectralTrees.Geometry
