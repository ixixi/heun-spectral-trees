module

public import HeunSpectralTrees.Periods.ConeBase

/-! # Transport of the cone primitive along any regular lifted arc -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {s : ℂ} {Q : ℂ[X]} {U : ℂ × ℂ → ℂ} {x : ℝ} {z y : ℝ → ℂ}

def coneAlong (k : ℕ) (U : ℂ × ℂ → ℂ) (s : ℂ) (z y : ℝ → ℂ) (x : ℝ) :=
  flatPrimitive k (U (s,z x)) (dz U (s,z x)) (y x)

theorem coneAlong_diff (hd : dz U (s,z x) ≠ 0) (ha : AnalyticAt ℂ U (s,z x))
    (hz : DifferentiableAt ℝ z x) (hy : DifferentiableAt ℝ y x) (k : ℕ) :
    DifferentiableAt ℝ (coneAlong k U s z y) x := by
  have h₀ := (analytic_at_slice ha).differentiableAt.hasDerivAt.comp x hz.hasDerivAt
  have h₁ := (analytic_at_slice (dz_analytic ha)).differentiableAt.hasDerivAt.comp x hz.hasDerivAt
  exact (h₀.differentiableAt.mul hy).div (h₁.differentiableAt.const_mul _)
    (mul_ne_zero (ofReal_ne_zero.mpr (coneExponent_pos k).ne') hd)

theorem coneAlong_deriv (hk : 0 < k) (hn : z x ≠ s) (hQ : Q.eval (z x) ≠ 0)
    (hd : dz U (s,z x) ≠ 0) (ha : AnalyticAt ℂ U (s,z x))
    (hz : DifferentiableAt ℝ z x) (hy : DifferentiableAt ℝ y x)
    (hu : ∀ᶠ a in 𝓝 x, coneIdentity k Q U (s,z a))
    (h : ∀ᶠ a in 𝓝 x, y a ^ k = (z a-s)/Q.eval (z a)) :
    HasDerivAt (coneAlong k U s z y) (omegaDensity z y x) x := by
  have h₀ : HasDerivAt (fun a => U (s,z a)) (dz U (s,z x) * deriv z x) x :=
    (analytic_at_slice ha).differentiableAt.hasDerivAt.comp x hz.hasDerivAt
  apply flatPrimitive_deriv (u := fun a => U (s,z a)) (x := x) (Y := y x) (v := deriv z x) hk (cone_nonzero hn hQ hu.self_of_nhds) hd
    (coneAlong_diff hd ha hz hy k) h₀ rfl
  have hc : Tendsto (fun a => (s,z a)) (𝓝 x) (𝓝 (s,z x)) :=
    tendsto_const_nhds.prodMk_nhds hz.continuousAt.tendsto
  filter_upwards [hu,h,hc.eventually ((dz_analytic ha).continuousAt.eventually_ne hd)]
    with a hu' hh hd'
  exact cone_lift_power hd' hu' hh

end HeunSpectralTrees.Periods
