module

public import HeunSpectralTrees.Main.RayBalance

/-! # Endpoint values of a trace with integrable derivative -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Set Filter Topology

theorem trace_ftc {f g : ℝ → ℂ}
    (hd : ∀ s ∈ Ioi (0:ℝ), HasDerivAt f (g s) s)
    (hi : IntegrableOn g (Ioi 0)) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) ∧
    Tendsto f (𝓝[>] 0) (𝓝 (limUnder atTop f - ∫ x in Ioi (0:ℝ), g x)) := by
  have ht := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hd hi
  refine ⟨ht,?_⟩
  have hl : Tendsto (fun s => ∫ x in Ioi (0:ℝ), (Ioi s).indicator g x)
      (𝓝[>] 0) (𝓝 (∫ x in Ioi (0:ℝ), g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
      (.of_forall fun s => hi.aestronglyMeasurable.indicator measurableSet_Ioi)
      (.of_forall fun s => ae_of_all _ fun x => (by apply norm_indicator_le_norm_self)) hi.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(gt_mem_nhds (show 0 < x from hx)).filter_mono nhdsWithin_le_nhds] with s hs
    exact (indicator_of_mem (mem_Ioi.mpr hs) g).symm
  refine (hl.const_sub _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have he := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x (hx : x ∈ Ici s) => hd x (hs'.trans_le hx))
    (hi.mono_set (Ioi_subset_Ioi hs'.le)) ht
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hs'.le),he,sub_sub_cancel]

end HeunSpectralTrees.Energy
