module

public import HeunSpectralTrees.Selection.ChartImage

/-!
# Pulling almost-everywhere statements back to regular charts
-/

@[expose] public noncomputable section

open MeasureTheory

namespace HeunSpectralTrees.Selection

variable {w : ℂ → ℂ} {K : Set ℂ}

theorem ae_chart_pullback (hm : Measurable w) (hk : MeasurableSet K)
    (hw : ∀ z ∈ K, AnalyticAt ℂ w z)
    (hinj : Set.InjOn w K) (hd : ∀ z ∈ K, deriv w z ≠ 0)
    {P : ℂ → Prop} (hp : ∀ᵐ z ∂volume, P z) :
    ∀ᵐ z ∂volume.restrict K, P (w z) := by
  let N := toMeasurable volume {z | ¬ P z}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hn : volume N = 0 := (measure_toMeasurable _).trans hp
  let S := K ∩ w ⁻¹' N
  have hs : MeasurableSet S := hk.inter (hm hN)
  have hi : w '' S ⊆ N := by rintro _ ⟨z,hz,rfl⟩; exact hz.2
  have hf (z : ℂ) (hz : z ∈ S) : HasFDerivWithinAt w (fderiv ℝ w z) S z :=
    ((hw z hz.1).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have ht := (lintegral_abs_det_fderiv_eq_addHaar_image volume hs hf
    (hinj.mono Set.inter_subset_left)).trans (measure_mono_null hi hn)
  have hzero := (lintegral_eq_zero_iff'
    (aemeasurable_ofReal_abs_det_fderivWithin volume hs hf)).mp ht
  have hs₀ : volume S = 0 := by
    by_contra h
    obtain ⟨z,hz,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h hzero
    change ENNReal.ofReal |(fderiv ℝ w z).det| = 0 at he
    rw [holomorphic_jacobian (hw z hz.1).differentiableAt] at he
    exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (pow_ne_zero 2
      (norm_ne_zero_iff.mpr (hd z hz.1))))).ne' he
  rw [ae_iff, Measure.restrict_apply' hk, Set.inter_comm]
  refine measure_mono_null ?_ hs₀
  intro z hz
  exact ⟨hz.1,subset_toMeasurable volume _ hz.2⟩

end HeunSpectralTrees.Selection
