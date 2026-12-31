module

public import HeunSpectralTrees.Periods.SlitSide
public import HeunSpectralTrees.Periods.PFOff
import Mathlib.Tactic.Linarith

/-! # Identification of the outgoing period on each open half-plane -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set Complex Selection
open scoped Topology

variable {k : ℕ} {t b c : ℂ} {μ : ProbabilityMeasure ℂ} {F : ℂ → ℂ}

def sidePeriod (A : Operator k) (c z : ℂ) :=
  slitPeriod k ((A.translate c).Q k).roots (z-c)

theorem sidePeriod_analytic (A : Operator k) {z : ℂ}
    (h : slitChart ((A.translate c).Q k).roots (z-c)) :
    AnalyticAt ℂ (sidePeriod A c) z :=
  (slit_analytic k h).comp (f := fun z : ℂ => z-c) (x := z) (analyticAt_id.sub analyticAt_const)

theorem sidePeriod_exterior (A : Operator k) (c : ℂ)
    (h : Tendsto A.spectralMeasure atTop (𝓝 μ)) :
    ∀ᶠ z in cobounded ℂ, cauchy μ z = sidePeriod A c z := by
  have he := slit_limit (A.translate c) (A.translate_limit c h)
  filter_upwards [(tendsto_sub_const_cobounded c).eventually he] with z hz
  rw [sidePeriod,← hz]
  change _ = ∫ x, 1/(z-c-x) ∂(Measure.map (fun x => x-c) (μ : Measure ℂ))
  rw [integral_map (by fun_prop : Measurable (fun x : ℂ => x-c)).aemeasurable
      (show Measurable (fun x : ℂ => 1/(z-c-x)) from measurable_const.div (measurable_const.sub measurable_id)).aestronglyMeasurable]
  simp only [sub_sub_sub_cancel_right,cauchy]

theorem sidePeriod_half (A : Operator k) (ht : (A.Q k).eval t ≠ 0) (hb : b ≠ 0)
    (hw : Tendsto A.spectralMeasure atTop (𝓝 μ))
    (h : ∀ z ∈ (A.Q k).rootSet ℂ, ((z-t)/b).re = 0)
    (hs : ∀ z ∈ (μ : Measure ℂ).support, ((z-t)/b).re = 0) :
    EqOn (cauchy μ) (sidePeriod A (t-b)) {z : ℂ | 0 < ((z-t)/b).re} := by
  have hu := eventually_cobounded_neighborhood (sidePeriod_exterior A (t-b) hw)
  obtain ⟨R,_,hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp hu
  let a := (|R|+‖t‖+1)/‖b‖
  have ha : 0 < a := div_pos (by positivity) (norm_pos_iff.mpr hb)
  have hz : 0 < ((t+a*b-t)/b).re := by
    rw [add_sub_cancel_left,mul_div_cancel_right₀ _ hb,ofReal_re]
    exact ha
  have hn : R ≤ ‖t+a*b‖ := by
    have h₀ := norm_sub_le (t+a*b) t
    rw [add_sub_cancel_left,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos ha,
      show a*‖b‖ = |R|+‖t‖+1 from div_mul_cancel₀ _ (norm_pos_iff.mpr hb).ne'] at h₀
    linarith [le_abs_self R]
  have hm : AnalyticOnNhd ℂ (cauchy μ) {z : ℂ | 0 < ((z-t)/b).re} :=
    (cauchy_analytic (Subset.rfl (s := (μ : Measure ℂ).support))).mono
      (fun z hh he => (ne_of_lt hh) (hs z he).symm)
  exact hm.eqOn_of_preconnected_of_eventuallyEq
    (fun z hz => sidePeriod_analytic A (slit_side A ht hb h (.inr hz)))
    (slit_half_convex t b).isPreconnected hz (hR hn)

theorem sidePeriod_germ (A : Operator k) (ht : (A.Q k).eval t ≠ 0) (hb : b ≠ 0)
    (hw : Tendsto A.spectralMeasure atTop (𝓝 μ))
    (h : ∀ z ∈ (A.Q k).rootSet ℂ, ((z-t)/b).re = 0)
    (hs : ∀ z ∈ (μ : Measure ℂ).support, ((z-t)/b).re = 0)
    (ha : AnalyticAt ℂ F t)
    (he : ∀ᶠ z in 𝓝 t, 0 < ((z-t)/b).re → cauchy μ z = F z) :
    F =ᶠ[𝓝 t] sidePeriod A (t-b) := by
  have hp := sidePeriod_analytic A (slit_side A ht hb h (.inl rfl))
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (he.and (ha.eventually_analyticAt.and hp.eventually_analyticAt))
  obtain ⟨z,hz⟩ := rightSide_nonempty (t := t) hb hr
  have hz' : F =ᶠ[𝓝 z] sidePeriod A (t-b) := by
    filter_upwards [(rightSide_open t b r).eventually_mem hz] with u hu'
    exact ((hu hu'.1).1 hu'.2).symm.trans (sidePeriod_half A ht hb hw h hs hu'.2)
  have h₀ : AnalyticOnNhd ℂ F (ball t r) := fun _ hh => (hu hh).2.1
  have hv := h₀.eqOn_of_preconnected_of_eventuallyEq (fun _ hh => (hu hh).2.2)
    (convex_ball t r).isPreconnected hz.1 hz'
  filter_upwards [ball_mem_nhds t hr] with u hu
  exact hv hu

end HeunSpectralTrees.Periods
