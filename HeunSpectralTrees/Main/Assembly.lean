module

public import HeunSpectralTrees.Main.Patch
public import HeunSpectralTrees.Main.RootClosure
public import HeunSpectralTrees.Main.Regularity
public import HeunSpectralTrees.Main.Hull
public import HeunSpectralTrees.Main.Product

/-! # Reduction to the remaining geometric assertions

The hypotheses in this section are explicit proof obligations. In particular
connectivity and separation of active derivatives
still have to be supplied from the geometry.
-/
@[expose] public noncomputable section

namespace HeunSpectralTrees

open Selection Geometry Periods Polynomial MeasureTheory Filter Topology Metric Bornology

variable {k : ℕ} (A : Operator k) {μ ν : ProbabilityMeasure ℂ}

theorem limit_from_multiplicity (hk : 1 < k)
    (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    (hc : IsPreconnected {x ∈ oneRayDomain k | (monicPolynomial x.1).Separable})
    (ha : ∀ w ∈ spectralTree k (A.Q k), (A.Q k).eval w ≠ 0 →
      DistinctActiveAt (fun t => metricHeight k (A.Q k) t - heightConstant k) w) :
    ∃ μ : ProbabilityMeasure ℂ, Tendsto A.spectralMeasure atTop (𝓝 μ) ∧
      logKernel μ =ᵐ[volume] (fun t => metricHeight k (A.Q k) t - heightConstant k) ∧
      (μ : Measure ℂ).support = spectralTree k (A.Q k) ∧
      IsCompact (spectralTree k (A.Q k)) ∧
      Tendsto (fun i => hausdorffDist ((A.spectralRoots i).toFinset : Set ℂ)
        (spectralTree k (A.Q k))) atTop (𝓝 0) ∧
      admissible k (A.Q k) μ ∧
      auxiliaryLocus k (A.Q k) = spectralTree k (A.Q k) ∧
      (μ : Measure ℂ).support ⊆ convexHull ℝ ((A.Q k).rootSet ℂ) := by
  have he := exceptionalSlice_eq_tree A hm
  have hu : centeredHeight ∘ jointPointOf A =
      fun t => metricHeight k (A.Q k) t - heightConstant k :=
    funext (centeredHeight_at A)
  have hp := patch_of_outer A hk hm
  have h := selection_limit A hk (oneRay_open A.pos) hc (simple_open k)
    (fun _ hx => centeredHeight_continuous A.pos hx) ((local_ray_formula A.pos).analytic A.pos) (fun _ h => h.2.1)
    (oneRay_exclusion A.pos) hp
    (by rw [he,hu]; exact fun _ _ hq => (local_ray_formula A.pos).envelope A.pos A.degree_top A.monic hm hq)
    (by rw [he,hu]; exact ha)
    (by rw [he]; exact fun _ => root_in_closure A.pos A.degree_top A.monic hm)
  rw [he,hu] at h
  obtain ⟨μ,hw,hpot,hs,hK,hhaus⟩ := h
  have hA : Operator.CoefficientsTendsto (fun _ => A) A :=
    fun _ _ _ _ => tendsto_const_nhds
  obtain ⟨had,hsub⟩ := hA.admissible_limit hk tendsto_id hw
  have ha' := (admissible_iff.mp had).2.2
  rw [hs] at ha'
  exact ⟨μ,hw,hpot,hs,hK,hhaus,had,(locus_subset_tree A hm).antisymm ha',hsub⟩

theorem limit_from_geometry (hk : 1 < k)
    (hn : ¬ Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ))
    (hc : IsPreconnected {x ∈ oneRayDomain k | (monicPolynomial x.1).Separable})
    (ha : ∀ w ∈ spectralTree k (A.Q k), (A.Q k).eval w ≠ 0 →
      DistinctActiveAt (fun t => metricHeight k (A.Q k) t - heightConstant k) w) :
    ∃ μ : ProbabilityMeasure ℂ, Tendsto A.spectralMeasure atTop (𝓝 μ) ∧
      logKernel μ =ᵐ[volume] (fun t => metricHeight k (A.Q k) t - heightConstant k) ∧
      (μ : Measure ℂ).support = spectralTree k (A.Q k) ∧
      IsCompact (spectralTree k (A.Q k)) ∧
      Tendsto (fun i => hausdorffDist ((A.spectralRoots i).toFinset : Set ℂ)
        (spectralTree k (A.Q k))) atTop (𝓝 0) ∧
      admissible k (A.Q k) μ ∧
      auxiliaryLocus k (A.Q k) = spectralTree k (A.Q k) ∧
      (μ : Measure ℂ).support ⊆ convexHull ℝ ((A.Q k).rootSet ℂ) := by
  exact limit_from_multiplicity A hk (multiplicity_lt_order A.degree_top hn) hc ha

theorem recovery_from_limit (h : Tendsto A.spectralMeasure atTop (𝓝 μ)) :
    Operator.recoverPolynomial k (fun m => ∫ z, z^m ∂(μ : Measure ℂ)) = A.Q k := by
  have ha : Operator.CoefficientsTendsto (fun _ => A) A :=
    fun _ _ _ _ => tendsto_const_nhds
  simp_rw [ha.limit_moments tendsto_id h]
  exact A.recoverPolynomial_moments

theorem support_from_limit (h : Tendsto A.spectralMeasure atTop (𝓝 μ))
    (hs : (μ : Measure ℂ).support = spectralTree k (A.Q k)) :
    spectralTree k (Operator.recoverPolynomial k (fun m => ∫ z, z^m ∂(μ : Measure ℂ))) =
      (μ : Measure ℂ).support := by
  rw [recovery_from_limit A h,hs]

theorem independent_of_lower_terms (B : Operator k) (h : A.Q k = B.Q k)
    (hA : Tendsto A.spectralMeasure atTop (𝓝 μ)) (hB : Tendsto B.spectralMeasure atTop (𝓝 ν))
    (hμ : logKernel μ =ᵐ[volume] (fun t => metricHeight k (A.Q k) t - heightConstant k))
    (hν : logKernel ν =ᵐ[volume] (fun t => metricHeight k (B.Q k) t - heightConstant k)) :
    μ = ν := by
  have compact (D : Operator k) (ρ : ProbabilityMeasure ℂ)
      (hD : Tendsto D.spectralMeasure atTop (𝓝 ρ)) :
      ∃ R : ℝ, (ρ : Measure ℂ) (closedBall 0 R)ᶜ = 0 := by
    have ha : Operator.CoefficientsTendsto (fun _ => D) D :=
      fun _ _ _ _ => tendsto_const_nhds
    obtain ⟨R,_,hr⟩ := ha.spectral_concentration tendsto_id
    exact ⟨R,concentration_of_convergence hD hr⟩
  obtain ⟨R,hR⟩ := compact A μ hA
  obtain ⟨S,hS⟩ := compact B ν hB
  rw [← h] at hν
  exact eq_of_ae_logKernel_eq (R := max R S)
    (measure_mono_null (Set.compl_subset_compl.mpr (closedBall_subset_closedBall
      (le_max_left _ _))) hR)
    (measure_mono_null (Set.compl_subset_compl.mpr (closedBall_subset_closedBall
      (le_max_right _ _))) hS)
    (hμ.trans hν.symm)

end HeunSpectralTrees
