module
public import HeunSpectralTrees.Phase.Velocity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Regularity on each compact band, allowing exceptional angles at any fixed time. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Velocity
open MeasureTheory Filter Set Real Topology

/-- The measure on one turn, in fraction-of-turn coordinates. -/
abbrev turn : Measure ℝ := volume.restrict (Ioc 0 1)


/-- A periodic function with first derivatives away from the moving seams. -/
structure Regular (f fθ ft : ℝ → ℝ → ℝ) : Prop where
  period : ∀ t, Function.Periodic (f t) (2*π)
  lipschitz : ∀ t, ∃ K, LipschitzWith K (f t)
  ae : ∀ t, ∀ᵐ w ∂turn, HasDerivAt (f t) (fθ t (2*π*w)) (2*π*w) ∧
    HasDerivAt (fun s => f s (2*π*w)) (ft t (2*π*w)) t ∧
      ContinuousAt (fun s => fθ s (2*π*w)) t
  loc : ∀ t, ∃ L ≥ (0:ℝ), ∀ᶠ s in 𝓝 t, ∀ w ∈ Ioc (0:ℝ) 1, |fθ s (2*π*w)| ≤ L ∧
    |f s (2*π*w)-f t (2*π*w)| ≤ L*|s-t|

variable {f fθ ft : ℝ → ℝ → ℝ}

theorem cont (hf : Regular f fθ ft) (t : ℝ) : Continuous (fun w => f t (2*π*w)) :=
  (hf.lipschitz t).choose_spec.continuous.comp (continuous_const.mul continuous_id')

theorem mem_turn : ∀ᵐ w ∂turn, w ∈ Ioc 0 1 := ae_restrict_mem measurableSet_Ioc

theorem int_angle {h : ℝ → ℝ} : IntervalIntegrable h volume 0 1 ↔ Integrable h turn :=
  intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one

theorem mean_turn (h : ℝ → ℝ) : (∫ w in (0:ℝ)..1, h w) = ∫ w, h w ∂turn :=
  intervalIntegral.integral_of_le zero_le_one

end HeunSpectralTrees.Velocity
