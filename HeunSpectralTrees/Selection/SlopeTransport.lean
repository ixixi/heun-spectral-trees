module

public import HeunSpectralTrees.Selection.SmoothSlope
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Transport of inequalities on a convex chart
-/

@[expose] public noncomputable section

open Filter Topology Metric MeasureTheory ContinuousLinearMap
open scoped Convolution

namespace HeunSpectralTrees.Selection

variable {u p : ℂ → ℝ} {x y : ℂ} {U : Set ℂ}

def smallBump (n : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨1/((n:ℝ)+1)/2, 1/((n:ℝ)+1), by positivity, half_lt_self (by positivity)⟩

theorem smallBump_tendsto : Tendsto (fun n ↦ (smallBump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem ae_smoothAverage (hu : LocallyIntegrable u volume) :
    ∀ᵐ x ∂volume, Tendsto (fun n ↦ smoothAverage u ((smallBump n).normed volume) x)
      atTop (𝓝 (u x)) := by
  have hr : ∀ᶠ n in atTop, (smallBump n).rOut ≤ 2*(smallBump n).rIn :=
    Eventually.of_forall fun _ ↦ by simp [smallBump]; linarith
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    smallBump_tendsto hr hu] with x hx
  refine hx.congr fun n ↦ ?_
  rw [convolution_eq_swap, smoothAverage, convolution_def]
  simp only [lsmul_apply, smul_eq_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

theorem smoothAverage_compare {r : ℝ} (hu : LocallyIntegrable u volume)
    (hup : IncreasingIn u (y-x) U)
    (hp : ContDiff ℝ 1 p) (hpos : ∀ z, 0 ≤ p z)
    (hs : Function.support p ⊆ ball 0 r) (hseg : cthickening r (segment ℝ x y) ⊆ U) :
    smoothAverage u p x ≤ smoothAverage u p y := by
  have hc : HasCompactSupport p := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) (hs.trans ball_subset_closedBall)
  let γ := fun t : ℝ ↦ x + t • (y-x)
  let V := smoothAverage u p
  have hd (t : ℝ) : HasDerivAt (V ∘ γ) (fderiv ℝ V (γ t) (y-x)) t := by
    have h₁ : HasDerivAt γ (y-x) t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (y-x)).const_add x
    exact (smoothAverage_derivative (γ t) (y-x) hu hc hp).1.hasFDerivAt.comp_hasDerivAt t h₁
  have hm : MonotoneOn (V ∘ γ) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hd t).deriv]
    have hmem : γ t ∈ segment ℝ x y := by
      rw [segment_eq_image']
      exact ⟨t,interior_subset ht,rfl⟩
    exact smoothAverage_nonneg_direction hu hup hp hpos hs
      ((closedBall_subset_cthickening hmem r).trans hseg)
  simpa [γ,V] using hm (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one

theorem ae_order_of_increasing (hu : LocallyIntegrable u volume)
    (ho : IsOpen U) (hc : Convex ℝ U) :
    ∀ᵐ x ∂volume, x ∈ U → ∀ᵐ y ∂volume, y ∈ U → IncreasingIn u (y-x) U → u x ≤ u y := by
  filter_upwards [ae_smoothAverage hu] with x hx hx'
  filter_upwards [ae_smoothAverage hu] with y hy hy' h
  have hk : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨r,hr,hseg⟩ := hk.exists_cthickening_subset_open ho
    (hc.segment_subset hx' hy')
  apply le_of_tendsto_of_tendsto hx hy
  filter_upwards [smallBump_tendsto.eventually (gt_mem_nhds hr)] with n hn
  exact smoothAverage_compare hu h ((smallBump n).contDiff_normed (n := 1))
    (smallBump n).nonneg_normed
    ((smallBump n).support_normed_eq.subset.trans (ball_subset_ball hn.le)) hseg

end HeunSpectralTrees.Selection
