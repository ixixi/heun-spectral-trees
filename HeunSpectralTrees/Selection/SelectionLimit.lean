module

public import HeunSpectralTrees.Selection.JointWeak
public import HeunSpectralTrees.Band.Enclosure

/-!
# The spectral limit conditional on the geometric inputs
-/

@[expose] public noncomputable section

open Filter Topology Metric MeasureTheory

namespace HeunSpectralTrees.Selection

variable {k : ℕ} (A : Operator k) {U : JointPoint k → ℝ}
  {D : Set (JointPoint k)}

/-- The inputs here concern the joint one-ray domain D, the geometric height U,
and the exterior germ. No information about the internal spectrum is assumed. -/
theorem selection_limit (hk : 1 < k)
    (hD : IsOpen D) (hc : IsPreconnected {x ∈ D | (monicPolynomial x.1).Separable})
    (hs : IsOpen {x : JointPoint k | (monicPolynomial x.1).Separable})
    (huc : ∀ x ∈ D, ContinuousAt U x)
    (hU : ∀ x ∈ D, (monicPolynomial x.1).Separable →
      ∀ a b : JointPoint k, ∀ z : ℂ, x = a + z • b →
        AnalyticAt ℝ (fun s : ℂ ↦ U (a + s • b)) z)
    (hr : ∀ x ∈ D, (monicPolynomial x.1).eval x.2 ≠ 0)
    (hsep : ∀ x ∈ D, ¬ ∃ σ : ProbabilityMeasure ℂ, IsCompact (σ : Measure ℂ).support ∧
      ∀ᵐ z ∂volume, cauchy σ z ^ k = (z-x.2)/(monicPolynomial x.1).eval z)
    (hpatch : ∃ x ∈ D, ∀ᶠ y in 𝓝 x, Tendsto
      (fun i ↦ normalizedDet A i y) atTop (𝓝 (U y)))
    (henv : ∀ w ∈ exceptionalSlice A D, (A.Q k).eval w ≠ 0 →
      FiniteEnvelopeAt (U ∘ jointPointOf A) w)
    (ha : ∀ w ∈ exceptionalSlice A D, (A.Q k).eval w ≠ 0 →
      DistinctActiveAt (U ∘ jointPointOf A) w)
    (hroot : ∀ w, (A.Q k).eval w = 0 →
      w ∈ closure {z ∈ exceptionalSlice A D | (A.Q k).eval z ≠ 0}) :
    ∃ μ : ProbabilityMeasure ℂ, Tendsto A.spectralMeasure atTop (𝓝 μ) ∧
      logKernel μ =ᵐ[volume] U ∘ jointPointOf A ∧
      (μ : Measure ℂ).support = exceptionalSlice A D ∧
      IsCompact (exceptionalSlice A D) ∧
      Tendsto (fun i ↦ hausdorffDist ((A.spectralRoots i).toFinset : Set ℂ)
        (exceptionalSlice A D)) atTop (𝓝 0) := by
  have hne : ∀ x ∈ D, ∃ r > 0, ∀ᶠ n in atTop, ∀ y ∈ ball x r, jointDet A n y ≠ 0 :=
    fun x hx ↦ joint_exclusion A hk (hr x hx) (hsep x hx)
  have hL := determinant_limit A hk hD hc hs huc hU hr hsep hpatch
  have hA : Operator.CoefficientsTendsto (fun _ ↦ A) A := fun _ _ _ _ ↦ tendsto_const_nhds
  obtain ⟨R,_,hR⟩ := hA.spectra_bounded (N := id) tendsto_id
  have hs : ∀ᶠ n in atTop, ((A.spectralRoots n).toFinset : Set ℂ) ⊆ closedBall 0 R := by
    filter_upwards [hR] with i hi
    intro t ht
    rw [mem_closedBall, dist_zero_right]
    exact hi t (Multiset.mem_toFinset.mp ht)
  obtain ⟨μ,hw,he⟩ := weak_of_joint_limit A hs hL henv ha
  have hsub : ∀ᶠ n in atTop, (A.spectralMeasure n : Measure ℂ).support ⊆ closedBall 0 R := by
    simpa only [support_spectralMeasure] using hs
  have hK : IsCompact (μ : Measure ℂ).support := by
    apply (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset Measure.isClosed_support
    apply support_of_eventually_closed isClosed_closedBall hw
    filter_upwards [hsub] with i hi
    exact measure_mono_null (Set.compl_subset_compl.mpr hi) Measure.measure_compl_support
  have heq := Set.Subset.antisymm (support_subset_exceptional A hw hne)
    (exceptional_subset_support A hK he henv ha hroot)
  refine ⟨μ,hw,he,heq,heq ▸ hK,?_⟩
  simpa only [support_spectralMeasure] using
    tendsto_hausdorffDist_of_exclusion hw (isCompact_closedBall _ _) hsub heq
      (exceptional_cluster A hne)

end HeunSpectralTrees.Selection
