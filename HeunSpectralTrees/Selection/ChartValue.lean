module

public import HeunSpectralTrees.Selection.RegularPotential
public import HeunSpectralTrees.Selection.ChartImage
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# A chart-independent representative of the logarithmic potential
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology

namespace HeunSpectralTrees.Selection

variable {μ : ProbabilityMeasure ℂ} {x : ℂ} {w : ℂ → ℂ} {V : Set ℂ}

/-- The essential limit is taken in the original plane. -/
def regularValue (μ : ProbabilityMeasure ℂ) (z : ℂ) : ℝ :=
  limUnder (𝓝 z ⊓ ae volume) (logKernel μ)

theorem neBot_ae_nhds (z : ℂ) : NeBot (𝓝 z ⊓ ae volume) := by
  refine inf_neBot_iff.mpr fun s hs t ht ↦ ?_
  obtain ⟨y,hy,hy'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Measure.measure_pos_of_mem_nhds volume hs).ne'
    (ae_restrict_of_ae (show ∀ᵐ y ∂volume, y ∈ t from ht))
  exact ⟨y,hy,hy'⟩

theorem regularValue_off_support (hs : IsCompact (μ : Measure ℂ).support)
    (hx : x ∉ (μ : Measure ℂ).support) : regularValue μ x = logKernel μ x := by
  have := neBot_ae_nhds x
  exact ((analyticAt_logKernel hs hx).continuousAt.tendsto.mono_left
    (inf_le_left (b := ae volume))).limUnder_eq

theorem chart_regularValue (hv : V ∈ 𝓝 x)
    (hw : AnalyticOnNhd ℂ w V) (hd : deriv w x ≠ 0)
    {W : ℂ → ℝ} (hc : ContinuousAt W x)
    (he : ∀ᵐ z ∂volume, z ∈ V → logKernel μ (w z) = W z) :
    regularValue μ (w x) = W x := by
  have := neBot_ae_nhds (w x)
  let N := {z ∈ V | logKernel μ (w z) ≠ W z}
  have hN : volume N = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp he)
    exact fun _ hz he' ↦ hz.2 (he' hz.1)
  have hD : DifferentiableOn ℝ w N := fun z hz ↦
    ((hw z hz.1).differentiableAt.restrictScalars ℝ).differentiableWithinAt
  have hn := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hD hN
  apply Filter.Tendsto.limUnder_eq
  intro s hs
  have hi : w '' (V ∩ W ⁻¹' s) ∈ 𝓝 (w x) := by
    rw [← (hw x (mem_of_mem_nhds hv)).hasStrictDerivAt.map_nhds_eq hd]
    exact image_mem_map (inter_mem hv (hc hs))
  refine mem_inf_iff_superset.mpr ⟨_,hi,(w '' N)ᶜ,?_,?_⟩
  · rwa [mem_ae_iff,compl_compl]
  rintro _ ⟨⟨z,⟨hz,hz'⟩,rfl⟩,hz''⟩
  have hz₀ : logKernel μ (w z) = W z :=
    Classical.byContradiction fun h ↦ hz'' ⟨z,⟨hz,h⟩,rfl⟩
  change logKernel μ (w z) ∈ s
  rwa [hz₀]

end HeunSpectralTrees.Selection
