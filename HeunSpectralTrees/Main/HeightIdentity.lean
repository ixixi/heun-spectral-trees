module

public import HeunSpectralTrees.Main.Assembly
public import HeunSpectralTrees.Selection.ChartIntegral
public import HeunSpectralTrees.Geometry.HeightContinuity

/-! # The unregularized logarithmic potential at every point, including vertices -/
@[expose] public noncomputable section
namespace HeunSpectralTrees
open Geometry Selection Polynomial MeasureTheory Filter Topology Set Bornology

variable {k : ℕ} (A : Operator k) {μ : ProbabilityMeasure ℂ}

theorem compact_spectralTree (hk : 1 < k)
    (hm : ∀ z, (A.Q k).rootMultiplicity z < k) :
    IsCompact (spectralTree k (A.Q k)) := by
  have hb : ∀ᶠ t in cobounded ℂ, t ∉ spectralTree k (A.Q k) := by
    filter_upwards [A.no_outer_tie hk hm] with t ht
    rintro (h|h)
    · exact ht.1 ((mem_roots A.monic.ne_zero).mp (Multiset.mem_toFinset.mp h))
    exact ht.2 h.2
  have hB : Bornology.IsBounded (spectralTree k (A.Q k)) := by
    rw [← isCobounded_compl_iff]
    exact hb
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_spectralTree A.pos A.degree_top A.monic hm,hB⟩

theorem spectral_height_identity (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    (hK : IsCompact (μ : Measure ℂ).support)
    (he : logKernel μ =ᵐ[volume] (fun t => metricHeight k (A.Q k) t - heightConstant k)) :
    logKernel μ = (fun t => metricHeight k (A.Q k) t - heightConstant k) ∧
    (∀ z, Integrable (fun x => Real.log ‖z-x‖) (μ : Measure ℂ)) ∧
    NullSingletonClass (μ : Measure ℂ) ∧ Continuous (logKernel μ) := by
  have hc := (continuous_metricHeight A.pos A.degree_top A.monic hm).sub
    (continuous_const (y:=heightConstant k))
  have h := logKernel_integrable_identity hK hc he
  have h' : logKernel μ = (fun t => metricHeight k (A.Q k) t - heightConstant k) :=
    funext fun z => (h z).2.2
  exact ⟨h',fun z => (h z).2.1,⟨fun z => measure_eq_zero_iff_ae_notMem.mpr (h z).1⟩,
    by rw [h']; exact hc⟩

theorem area_zero_of_separation (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    (ha : ∀ w ∈ spectralTree k (A.Q k), (A.Q k).eval w ≠ 0 →
      DistinctActiveAt (fun t => metricHeight k (A.Q k) t - heightConstant k) w) :
    volume (spectralTree k (A.Q k)) = 0 := by
  refine measure_eq_zero_iff_ae_notMem.mpr ?_
  filter_upwards [ae_no_distinct_active (fun t => metricHeight k (A.Q k) t - heightConstant k),
    ae_eval_ne_zero volume A.monic.ne_zero] with w hw hq h
  exact hw ((local_ray_formula A.pos).envelope A.pos A.degree_top A.monic hm hq) (ha w h hq)

end HeunSpectralTrees
