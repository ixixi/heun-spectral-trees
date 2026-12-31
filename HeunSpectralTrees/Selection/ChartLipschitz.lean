module

public import HeunSpectralTrees.Selection.ChartPrimitive

/-!
# A continuous representative in the flat chart
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Complex

namespace HeunSpectralTrees.Selection

variable {F : ℂ → ℂ} {H p : ℂ → ℝ} {U : Set ℂ} {x : ℂ}

theorem smoothAverage_norm_fderiv {r : ℝ}
    (hH : LocallyIntegrable H volume) (hd : ChartDerivative H F U)
    (hf : ∀ᵐ z ∂volume, z ∈ U → ‖F z‖ = 1)
    (hp : ContDiff ℝ 1 p) (hpos : ∀ z, 0 ≤ p z) (hI : (∫ z, p z) = 1)
    (hs : Function.support p ⊆ ball 0 r) (hx : closedBall x r ⊆ U) :
    ‖fderiv ℝ (smoothAverage H p) x‖ ≤ 1 := by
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
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have he (z : ℂ) : fderiv ℝ q z v = -fderiv ℝ p (x-z) v := by
    have hh := ((hp.differentiable one_ne_zero) (x-z)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_sub x)
    have h : fderiv ℝ q z = (fderiv ℝ p (x-z)).comp (-(1 : ℂ →L[ℝ] ℂ)) := hh.fderiv
    rw [h]
    simp
  have h := hd v q hqc hq ((closure_minimal hsq isClosed_closedBall).trans hx)
  simp only [he,mul_neg,integral_neg,neg_inj] at h
  rw [(smoothAverage_derivative x v hH hc hp).2,h]
  have hqI : (∫ z, q z) = 1 := (integral_sub_left_eq_self p volume x).trans hI
  refine (norm_integral_le_integral_norm _).trans ?_
  have hqi := hq.continuous.integrable_of_hasCompactSupport (μ := volume) hqc
  calc
    _ ≤ ∫ z, q z * ‖v‖ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hqi.mul_const _) ?_
      filter_upwards [hf] with z hz
      by_cases hqz : q z = 0
      · simp [hqz]
      have hul := hz (hx (hsq hqz))
      have hr := abs_re_le_norm (F z*v)
      rw [norm_mul,hul,one_mul] at hr
      rw [norm_mul, Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ q z from hpos _),
        mul_comm (q z)]
      exact mul_le_mul_of_nonneg_right hr (hpos _)
    _ = _ := by rw [integral_mul_const, hqI]

theorem chart_representative (ho : IsOpen U) (hc : Convex ℝ U)
    (hH : LocallyIntegrable H volume) (hd : ChartDerivative H F U)
    (hf : ∀ᵐ z ∂volume, z ∈ U → ‖F z‖ = 1) :
    ∃ W : ℂ → ℝ, LipschitzWith 1 W ∧ (∀ᵐ z ∂volume, z ∈ U → H z = W z) := by
  let V := fun n ↦ smoothAverage H ((smallBump n).normed volume)
  let T := {z ∈ U | Tendsto (fun n ↦ V n z) atTop (𝓝 (H z))}
  have hL : LipschitzOnWith 1 H T := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro y hy x hx
    simp only [NNReal.coe_one]
    have hk : IsCompact (segment ℝ x y) := by
      rw [segment_eq_image']
      exact isCompact_Icc.image (by fun_prop)
    obtain ⟨r,hr,hseg⟩ := hk.exists_cthickening_subset_open ho
      (hc.segment_subset hx.1 hy.1)
    apply le_of_tendsto (hy.2.sub hx.2).norm
    filter_upwards [smallBump_tendsto.eventually (gt_mem_nhds hr)] with n hn
    have hp := (smallBump n).contDiff_normed (n := 1) (μ := volume)
    have hs := (smallBump n).support_normed_eq (μ := volume)
    have hs' := hs.subset.trans (ball_subset_ball hn.le)
    have hcp : HasCompactSupport ((smallBump n).normed volume) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        (hs'.trans ball_subset_closedBall)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (smoothAverage_derivative z 0 hH hcp hp).1)
      (fun z hz ↦ smoothAverage_norm_fderiv hH hd hf hp (smallBump n).nonneg_normed
        (smallBump n).integral_normed hs' ((closedBall_subset_cthickening hz r).trans hseg))
      (convex_segment _ _) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  obtain ⟨W,hW,he⟩ := hL.extend_real
  refine ⟨W,hW,?_⟩
  filter_upwards [ae_smoothAverage hH] with z hz hz'
  exact he (show z ∈ T from ⟨hz',hz⟩)

end HeunSpectralTrees.Selection
