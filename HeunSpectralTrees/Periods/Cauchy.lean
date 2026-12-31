module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exterior Cauchy transforms of finite measures

The integral below unfolds to the same Bochner integral as in the
eigenpolynomial plane. We work with arbitrary finite positive measures.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open MeasureTheory Filter Bornology Metric Set
open scoped Topology

variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The Cauchy transform is differentiable everywhere off the support,
with explicit locally uniform domination. -/
theorem cauchy_hasDerivAt {z : ℂ} (hz : z ∉ μ.support) :
    HasDerivAt (fun w : ℂ => ∫ x, 1 / (w - x) ∂μ)
      (∫ x, -1 / (z - x) ^ 2 ∂μ) z := by
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp (μ.isOpen_compl_support.mem_nhds hz)
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hd (x : ℂ) (hx : x ∈ μ.support) (w : ℂ) (hw : w ∈ ball z r) :
      r ≤ ‖w - x‖ := by
    have hv : ε ≤ dist x z := le_of_not_gt fun h => hs (mem_ball.mpr h) hx
    have ht := dist_triangle x w z
    rw [dist_comm x w, dist_eq_norm w x] at ht
    rw [mem_ball] at hw
    dsimp [r] at *
    linarith
  let F := fun w x : ℂ => 1 / (w - x)
  let d := fun w x : ℂ => -1 / (w - x) ^ 2
  have hm (w : ℂ) : AEStronglyMeasurable (F w) μ :=
    (measurable_const.div (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hn : AEStronglyMeasurable (d z) μ :=
    (measurable_const.div ((measurable_const.sub measurable_id).pow_const 2)).aestronglyMeasurable
  have hi : Integrable (F z) μ := by
    refine (integrable_const (r⁻¹)).mono' (hm z) ?_
    filter_upwards [Measure.support_mem_ae] with x hx
    dsimp [F]
    rw [one_div, norm_inv]
    exact inv_anti₀ hr (hd x hx z (mem_ball_self hr))
  have hb : ∀ᵐ x ∂μ, ∀ w ∈ ball z r, ‖d w x‖ ≤ 1 / r ^ 2 := by
    filter_upwards [Measure.support_mem_ae] with x hx
    intro w hw
    dsimp [d]
    rw [norm_div, norm_neg, norm_one, norm_pow]
    exact one_div_le_one_div_of_le (pow_pos hr 2) (pow_le_pow_left₀ hr.le (hd x hx w hw) 2)
  have hdiff : ∀ᵐ x ∂μ, ∀ w ∈ ball z r, HasDerivAt (fun s => F s x) (d w x) w := by
    filter_upwards [Measure.support_mem_ae] with x hx
    intro w hw
    have h0 := norm_pos_iff.mp (hr.trans_le (hd x hx w hw))
    simpa [F, d, one_div] using! ((hasDerivAt_id' w).sub_const x).inv h0
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := d) (bound := fun _ => 1 / r ^ 2) (ball_mem_nhds z hr)
    (Eventually.of_forall hm) hi hn hb (integrable_const _) hdiff).2

theorem cauchy_analytic {T : Set ℂ} (hμ : μ.support ⊆ T) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ x, 1 / (z - x) ∂μ) Tᶜ := by
  intro z hz
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have he : z ∈ μ.supportᶜ := fun hx => hz (hμ hx)
  filter_upwards [μ.isOpen_compl_support.mem_nhds he] with w hw
  exact (cauchy_hasDerivAt hw).differentiableAt

/-- Equality near infinity propagates to every point off one common compact
support when that complement is connected. -/
theorem cauchy_eq_of_germ {T : Set ℂ} (ht : IsCompact T)
    (hc : IsPreconnected Tᶜ) (hμ : μ.support ⊆ T) (hν : ν.support ⊆ T)
    (he : ∀ᶠ (z : ℂ) in cobounded ℂ, (∫ x, 1 / (z - x) ∂μ) = ∫ x, 1 / (z - x) ∂ν) :
    ∀ z : ℂ, z ∉ T → (∫ x, 1 / (z - x) ∂μ) = ∫ x, 1 / (z - x) ∂ν := by
  obtain ⟨R, _, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp he
  have hT : ∀ᶠ z in cobounded ℂ, z ∈ Tᶜ := by
    rw [Metric.cobounded_eq_cocompact]
    exact ht.compl_mem_cocompact
  obtain ⟨u, hu, hru⟩ := (hT.and (tendsto_norm_cobounded_atTop.eventually
    (eventually_gt_atTop R))).exists
  have hl := (cauchy_analytic hμ).eqOn_of_preconnected_of_eventuallyEq (cauchy_analytic hν)
    hc hu (by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hru)] with w hw
      exact hR (show w ∈ {x : ℂ | R ≤ ‖x‖} from le_of_lt hw))
  exact fun _ hz => hl hz

end HeunSpectralTrees.Periods

