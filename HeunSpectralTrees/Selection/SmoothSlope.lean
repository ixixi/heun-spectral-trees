module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Smooth averages and directional monotonicity
-/

@[expose] public noncomputable section

open Filter Topology Metric MeasureTheory ContinuousLinearMap
open scoped Convolution

namespace HeunSpectralTrees.Selection

variable {u p : ℂ → ℝ} {v x : ℂ}

/-- A nonnegative directional distributional derivative on an open chart. -/
def IncreasingIn (u : ℂ → ℝ) (v : ℂ) (U : Set ℂ) : Prop :=
  ∀ p : ℂ → ℝ, HasCompactSupport p → ContDiff ℝ 1 p → (∀ z, 0 ≤ p z) →
    tsupport p ⊆ U → (∫ z, u z * fderiv ℝ p z v) ≤ 0

def smoothAverage (u p : ℂ → ℝ) : ℂ → ℝ :=
  u ⋆[lsmul ℝ ℝ, volume] p

theorem smoothAverage_derivative (x v : ℂ) (hu : LocallyIntegrable u volume)
    (hc : HasCompactSupport p) (hp : ContDiff ℝ 1 p) :
    DifferentiableAt ℝ (smoothAverage u p) x ∧
      fderiv ℝ (smoothAverage u p) x v = ∫ z, u z * fderiv ℝ p (x-z) v := by
  have hd := hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hu hp x
  refine ⟨hd.differentiableAt, ?_⟩
  rw [smoothAverage,hd.fderiv,convolution_precompR_apply _ hu (hc.fderiv ℝ)
    (hp.continuous_fderiv one_ne_zero)]
  rfl

theorem smoothAverage_nonneg_direction {U : Set ℂ} {r : ℝ}
    (hu : LocallyIntegrable u volume) (hup : IncreasingIn u v U)
    (hp : ContDiff ℝ 1 p) (hpos : ∀ z, 0 ≤ p z)
    (hs : Function.support p ⊆ ball 0 r) (hx : closedBall x r ⊆ U) :
    0 ≤ fderiv ℝ (smoothAverage u p) x v := by
  have hc : HasCompactSupport p := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) (hs.trans ball_subset_closedBall)
  let q := fun z ↦ p (x-z)
  have hq : ContDiff ℝ 1 q := hp.comp (contDiff_const.sub contDiff_id)
  have hsq : Function.support q ⊆ closedBall x r := by
    intro z hz
    have hpz := hs (show x-z ∈ Function.support p from hz)
    rw [mem_ball,dist_zero_right,← dist_eq_norm,dist_comm] at hpz
    exact mem_closedBall.mpr hpz.le
  have hqc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsq
  have hd (z : ℂ) : fderiv ℝ q z v = -fderiv ℝ p (x-z) v := by
    have hh := ((hp.differentiable one_ne_zero) (x-z)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_sub x)
    have he : fderiv ℝ q z = (fderiv ℝ p (x-z)).comp (-(1 : ℂ →L[ℝ] ℂ)) := hh.fderiv
    rw [he]
    simp
  have h := hup q hqc hq (fun _ ↦ hpos _) ((closure_minimal hsq isClosed_closedBall).trans hx)
  simp only [hd, mul_neg, integral_neg, neg_nonpos] at h
  rwa [(smoothAverage_derivative x v hu hc hp).2]

end HeunSpectralTrees.Selection
