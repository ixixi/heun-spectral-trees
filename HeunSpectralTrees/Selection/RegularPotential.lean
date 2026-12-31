module

public import HeunSpectralTrees.Selection.DiskPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Real analyticity of the logarithmic potential off the support
-/

@[expose] public noncomputable section

open Filter Topology Metric MeasureTheory Real

namespace HeunSpectralTrees.Selection

variable {μ : ProbabilityMeasure ℂ} {w : ℂ}

theorem integrable_log_off_support (hK : IsCompact (μ : Measure ℂ).support)
    (hw : w ∉ (μ : Measure ℂ).support) :
    Integrable (fun x ↦ log ‖w-x‖) (μ : Measure ℂ) := by
  have hc : ContinuousOn (fun x ↦ log ‖w-x‖) (μ : Measure ℂ).support :=
    (continuous_const.sub continuous_id').norm.continuousOn.log
      fun x hx ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (show w ≠ x from fun he ↦ hw (he.symm ▸ hx)))
  have hi := hc.integrableOn_compact (μ := (μ : Measure ℂ)) hK
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (s := (μ : Measure ℂ).support) (μ : Measure ℂ).support_mem_ae] at hi

theorem analyticAt_logKernel (hK : IsCompact (μ : Measure ℂ).support)
    (hw : w ∉ (μ : Measure ℂ).support) : AnalyticAt ℝ (logKernel μ) w := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds hw)
  let f := fun x : ℂ ↦ (x-w)⁻¹
  have hf : Measurable f := by unfold f; fun_prop
  let ν := μ.map f
  have hν : (ν : Measure ℂ) (closedBall 0 r⁻¹)ᶜ = 0 := by
    rw [show ν = μ.map f from rfl, ProbabilityMeasure.map_apply' μ hf.aemeasurable
      measurableSet_closedBall.compl]
    have hx : ∀ᵐ x ∂(μ : Measure ℂ), f x ∈ closedBall 0 r⁻¹ := by
      filter_upwards [(μ : Measure ℂ).support_mem_ae] with x hx
      have he : r ≤ ‖x-w‖ := by
        rw [← dist_eq_norm]
        exact not_lt.mp fun ht ↦ hs (mem_ball.mpr ht) hx
      rw [mem_closedBall, dist_zero_right, show f x = (x-w)⁻¹ from rfl,norm_inv]
      exact (inv_le_inv₀ (hr.trans_le he) hr).mpr he
    exact hx
  have hlocal : logKernel μ =ᶠ[𝓝 w]
      fun z ↦ logKernel μ w + (diskPrimitive ν (z-w)).re := by
    filter_upwards [ball_mem_nhds w hr] with z hz
    have hz' : ‖z-w‖ < r := by rw [← dist_eq_norm]; exact mem_ball.mp hz
    rw [re_diskPrimitive hν hz', ← sub_eq_iff_eq_add', logKernel, logKernel,
      ← integral_sub (integrable_log_off_support hK (hs hz)) (integrable_log_off_support hK hw),
      show ν = μ.map f from rfl, ProbabilityMeasure.toMeasure_map,
      integral_map hf.aemeasurable (by apply Measurable.aestronglyMeasurable; fun_prop)]
    apply integral_congr_ae
    filter_upwards [(μ : Measure ℂ).support_mem_ae] with x hx
    have hne : w-x ≠ 0 := sub_ne_zero.mpr fun he ↦ hw (he.symm ▸ hx)
    have hne' : z-x ≠ 0 := sub_ne_zero.mpr fun he ↦ hs hz (he.symm ▸ hx)
    have he : 1 - (z-w)*f x = (z-x)/(w-x) := by
      unfold f
      rw [← neg_sub w x, inv_neg]
      field_simp
      ring
    rw [he,norm_div,log_div (norm_ne_zero_iff.mpr hne') (norm_ne_zero_iff.mpr hne)]
  have ha := analytic_re_diskPrimitive hν (w-w)
    (by simpa only [sub_self] using (mem_ball_self hr : (0 : ℂ) ∈ ball 0 r))
  exact (analyticAt_const.add
    (ha.fun_comp (f := fun z ↦ z-w) (analyticAt_id.sub analyticAt_const))).congr hlocal.symm

end HeunSpectralTrees.Selection
