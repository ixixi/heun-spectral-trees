module

public import HeunSpectralTrees.Periods.Rotation
import Mathlib.Topology.DiscreteSubset

/-! # Testing a countable catalogue of local real-analytic germs -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Complex Filter Set TopologicalSpace Metric
open scoped Topology

def trialSet (f : ℝ → ℂ) (b : ℂ) :=
  {x | AnalyticAt ℝ f x ∧ ¬ f =ᶠ[𝓝 x] 0 ∧ (f x / b).re = 0}

theorem rotation_trials (f : ℝ → ℂ) :
    ∃ E : Set ℂ, E.Countable ∧ ∀ b : ℂ, ‖b‖ = 1 → b ∉ E → (trialSet f b).Countable := by
  let pair (w : ℂ) := ({w / ((‖w‖ : ℂ) * I), w / ((-‖w‖ : ℂ) * I)} : Set ℂ)
  refine ⟨⋃ n, pair (f (denseSeq ℝ n)), countable_iUnion fun n => ?_, ?_⟩
  · exact (countable_singleton _).insert _
  intro b hb he
  have hb' : b ≠ 0 := norm_ne_zero_iff.mp (hb.trans_ne one_ne_zero)
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  apply isDiscrete_iff_nhdsNE.mpr
  intro x hx
  have ha : AnalyticAt ℝ (fun u => f u / b) x :=
    hx.1.div (analyticAt_const (v := b)) hb'
  have hr : AnalyticAt ℝ (fun u => (f u / b).re) x :=
    (Complex.reCLM.analyticAt _).comp ha
  have hn : ∀ᶠ u in 𝓝[≠] x, f u ≠ 0 :=
    hx.1.eventually_eq_zero_or_eventually_ne_zero.resolve_left hx.2.1
  rw [inf_principal_eq_bot]
  rcases hr.eventually_eq_zero_or_eventually_ne_zero with h|h
  · exfalso
    obtain ⟨v,hv₁,hv₂,hv₃⟩ := (hn.and
      (((eventually_eventually_nhds.mpr h).and hx.1.eventually_analyticAt).filter_mono
        nhdsWithin_le_nhds)).exists
    have hv := (hv₃.continuousAt.eventually_ne hv₁).and hv₂
    obtain ⟨r,hr',hrr⟩ := Metric.eventually_nhds_iff.mp hv
    obtain ⟨n,hn'⟩ := (denseRange_denseSeq ℝ).exists_dist_lt v hr'
    have hc := hrr (by rwa [dist_comm] : dist (denseSeq ℝ n) v < r)
    exact he (mem_iUnion.mpr ⟨n,exceptional_rotation_pair hc.1 hb hc.2⟩)
  · filter_upwards [h] with u hu
    exact fun h' => hu h'.2.2

end HeunSpectralTrees.Periods
