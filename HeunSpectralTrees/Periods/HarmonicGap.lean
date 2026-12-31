module

public import Mathlib.MeasureTheory.Measure.Support
public import HeunSpectralTrees.Selection.LogUniqueness
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! # A harmonic neighborhood of a logarithmic potential contains no support -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open MeasureTheory Filter Set Metric Selection InnerProductSpace
open scoped Topology

variable {t : ℂ} {μ : ProbabilityMeasure ℂ} {A B : ℂ → ℂ} {c : ℝ}

theorem harmonic_gap (hs : IsCompact (μ : Measure ℂ).support)
    (ha : AnalyticAt ℂ A t) (he : logKernel μ =ᶠ[𝓝 t] fun z => (A z).re) :
    t ∉ (μ : Measure ℂ).support := by
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp (ha.eventually_analyticAt.and he)
  obtain ⟨R,hR⟩ := hs.exists_bound_of_continuousOn continuous_id.continuousOn
  have hμ : (μ : Measure ℂ) (closedBall 0 R)ᶜ = 0 := by
    have h : ∀ᵐ z ∂(μ : Measure ℂ), z ∈ closedBall 0 R := by
      filter_upwards [(μ : Measure ℂ).support_mem_ae] with z hz
      rw [mem_closedBall,dist_zero_right]
      exact hR z hz
    exact h
  have hav (a : ℝ) (h₁ : 0 < a) (h₂ : a ≤ r) : Selection.average μ (clippedLog a) t = (A t).re := by
    have hsub : closedBall t |a| ⊆ closedBall t r := closedBall_subset_closedBall
      (by rwa [abs_of_pos h₁])
    have hh : HarmonicOnNhd (fun z => (A z).re) (closedBall t |a|) :=
      fun _ h => (hu (hsub h)).1.harmonicAt_re
    rw [← circle_mean_logKernel t h₁ hμ,← hh.circleAverage_eq]
    apply Real.circleAverage_congr_sphere
    exact fun _ hz => (hu (hsub (sphere_subset_closedBall hz))).2
  have h₀ : (∫ x, logBump r (t-x) ∂(μ : Measure ℂ)) = 0 := by
    rw [← Selection.average,average_logBump hr hμ,hav r hr le_rfl,hav (r/2) (half_pos hr)
      (half_lt_self hr).le,sub_self]
  have hi : Integrable (fun x => logBump r (t-x)) (μ : Measure ℂ) := by
    have hc := (continuous_logBump hr).comp ((continuous_const (y := t)).sub continuous_id)
    have hu' := hc.continuousOn.integrableOn_compact (μ := (μ : Measure ℂ)) hs
    rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (s := (μ : Measure ℂ).support) (μ : Measure ℂ).support_mem_ae] at hu'
    exact hu'
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => logBump_nonneg hr (t-x)) hi).mp h₀
  have hnull : (μ : Measure ℂ) (ball t (r/2)) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hz] with x hx
    intro h
    rw [mem_ball,dist_comm,dist_eq_norm] at h
    simp only [logBump,clippedLog,max_eq_left h.le,
      max_eq_left (h.trans (half_lt_self hr)).le,Pi.zero_apply] at hx
    exact (Real.log_lt_log (half_pos hr) (half_lt_self hr)).ne' (sub_eq_zero.mp hx)
  intro ht
  exact ((Measure.mem_support_iff_forall t).mp ht _ (ball_mem_nhds t (half_pos hr))).ne' hnull

theorem two_branch_gap (hs : IsCompact (μ : Measure ℂ).support)
    (ha : AnalyticAt ℂ A t) (hb : AnalyticAt ℂ B t)
    (he : logKernel μ =ᶠ[𝓝 t] fun z => max (-(A z).re) (-(B z).re)-c) :
    ∀ᶠ z in 𝓝 t, (A z).re ≠ (B z).re → z ∉ (μ : Measure ℂ).support := by
  filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt,
    eventually_eventually_nhds.mpr he] with z hz hw h
  intro hn
  have ha' := Complex.continuous_re.continuousAt.comp hz.continuousAt
  have hb' := Complex.continuous_re.continuousAt.comp hw.continuousAt
  rcases lt_or_gt_of_ne hn with h₁|h₁
  · refine harmonic_gap hs (A := fun u => -A u-(c:ℂ)) (hz.neg.sub analyticAt_const) ?_
    filter_upwards [h,ha'.eventually_lt hb' h₁] with u hu hu'
    change (A u).re < (B u).re at hu'
    simp only [hu,max_eq_left (neg_le_neg hu'.le),Complex.sub_re,Complex.neg_re,Complex.ofReal_re]
  · refine harmonic_gap hs (A := fun u => -B u-(c:ℂ)) (hw.neg.sub analyticAt_const) ?_
    filter_upwards [h,hb'.eventually_lt ha' h₁] with u hu hu'
    change (B u).re < (A u).re at hu'
    simp only [hu,max_eq_right (neg_le_neg hu'.le),Complex.sub_re,Complex.neg_re,Complex.ofReal_re]

end HeunSpectralTrees.Periods
