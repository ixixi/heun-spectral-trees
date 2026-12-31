module

public import HeunSpectralTrees.Geometry.JointSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Analytic solutions of the Euler equation at a nonnegative exponent -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {f : ℂ → ℂ} {a : ℝ}

theorem analytic_dslope_zero (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (dslope f 0) 0 := by
  have h : AnalyticAt ℂ (fun p : ℂ × ℂ => f p.2) (0,0) :=
    hf.comp (f := fun q : ℂ × ℂ => q.2)
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0,0))
  exact analytic_at_slice (joint_dslope_analytic h)

theorem dslope_zero_mul (f : ℂ → ℂ) (z : ℂ) :
    z * dslope f 0 z = f z - f 0 := by
  by_cases hz : z = 0
  · simp [hz]
  rw [dslope_of_ne _ hz,slope_def_field,sub_zero,mul_div_cancel₀ _ hz]

theorem euler_positive (ha : 0 < a) (hf : AnalyticAt ℂ f 0) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), (a:ℂ)*B z + z*deriv B z = f z := by
  have h : AnalyticAt ℂ (fun p : ℂ × ℂ => deriv f p.2) (0,0) :=
    hf.deriv.comp (g := deriv f) (f := fun q : ℂ × ℂ => q.2)
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0,0))
  obtain ⟨H,hH,h₁⟩ := powerMean_chart h ha.le
  let J := fun z => H (0,z)
  have hJ : AnalyticAt ℂ J 0 := analytic_at_slice hH
  have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
  refine ⟨fun z => (f z-z*J z)/(a:ℂ),(hf.sub (analyticAt_id.mul hJ)).div analyticAt_const ha',?_⟩
  have ht : Tendsto (fun z : ℂ => ((0:ℂ),z)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually h₁,hJ.eventually_analyticAt,hf.eventually_analyticAt]
    with z he hz hf'
  change ((a:ℂ)+1)*J z + z*deriv J z = deriv f z at he
  have hd := ((hf'.differentiableAt.hasDerivAt.fun_sub
    ((hasDerivAt_id' z).fun_mul hz.differentiableAt.hasDerivAt)).div_const (a:ℂ)).deriv
  rw [hd,← he]
  field_simp
  ring

theorem euler_zero (hf : AnalyticAt ℂ f 0) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ B 0 = 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), z*deriv B z = f z - f 0 := by
  have h : AnalyticAt ℂ (fun p : ℂ × ℂ => dslope f 0 p.2) (0,0) :=
    (analytic_dslope_zero hf).comp (f := fun q : ℂ × ℂ => q.2)
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0,0))
  obtain ⟨H,hH,h₀,h₁⟩ := regular_primitive h
  refine ⟨fun z => H (0,z),analytic_at_slice hH,h₀ 0,?_⟩
  have ht : Tendsto (fun z : ℂ => ((0:ℂ),z)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually h₁] with z he
  rw [he.deriv,dslope_zero_mul]

end HeunSpectralTrees.Geometry
