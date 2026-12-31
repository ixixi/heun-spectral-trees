module

public import HeunSpectralTrees.Main.Collinear

/-! # Exterior expansions and convergence to a full convex hull -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Polynomial MeasureTheory Metric Bornology Filter Topology Selection

variable {k : ℕ} (A : Operator k) {μ : ProbabilityMeasure ℂ}

theorem limit_cauchy (hμ : Tendsto A.spectralMeasure atTop (𝓝 μ)) :
    ∀ᶠ z in cobounded ℂ, HasSum (fun m : ℕ => A.moment m / z^(m+1)) (cauchy μ z) := by
  have ha : CoefficientsTendsto (fun _ => A) A := fun _ _ _ _ => tendsto_const_nhds
  obtain ⟨R,hR,hb⟩ := ha.spectral_concentration tendsto_id
  have hs := Measure.support_subset_of_isClosed isClosed_closedBall
    (concentration_of_convergence hμ hb)
  filter_upwards [eventually_cobounded_le_norm (R+1)] with z hz
  have h := cauchy_series (μ := μ) hR (fun x hx => by
    simpa only [mem_closedBall,dist_zero_right] using hs hx) ((lt_add_one R).trans_le hz)
  simp_rw [ha.limit_moments tendsto_id hμ] at h
  exact h

theorem cluster_in_hull (hk : 1 < k) (φ : ℕ → ℕ) (z : ℕ → ℂ) (w : ℂ) (hφ : StrictMono φ)
    (hz : ∀ i, z i ∈ (A.spectralMeasure (φ i) : Measure ℂ).support)
    (hw : Tendsto z atTop (𝓝 w)) :
    w ∈ convexHull ℝ ((A.Q k).rootSet ℂ) := by
  by_cases he : (A.Q k).eval w = 0
  · exact subset_convexHull ℝ _ (by rwa [mem_rootSet_of_ne A.monic.ne_zero,coe_aeval_eq_eval])
  have ha : CoefficientsTendsto (fun _ => A) A := fun _ _ _ _ => tendsto_const_nhds
  obtain ⟨σ,_,ht,hs,_⟩ := spectral_test (A := fun _ => A) (B := A) hk hφ.tendsto_atTop
    ha (Eventually.of_forall fun i => isRoot_of_mem_roots
      (by
        have hzi := hz i
        rw [support_spectralMeasure] at hzi
        exact Multiset.mem_toFinset.mp hzi)) hw he
  exact hs ht

theorem hausdorff_of_full_hull (hk : 1 < k) (hμ : Tendsto A.spectralMeasure atTop (𝓝 μ))
    (h : (μ : Measure ℂ).support = convexHull ℝ ((A.Q k).rootSet ℂ)) :
    Tendsto (fun i => hausdorffDist ((A.spectralRoots i).toFinset : Set ℂ)
      (convexHull ℝ ((A.Q k).rootSet ℂ))) atTop (𝓝 0) := by
  have ha : CoefficientsTendsto (fun _ => A) A := fun _ _ _ _ => tendsto_const_nhds
  obtain ⟨R,_,hb⟩ := ha.spectral_concentration tendsto_id
  have hs : ∀ᶠ n in atTop, (A.spectralMeasure n : Measure ℂ).support ⊆ closedBall 0 R :=
    hb.mono fun _ hn => Measure.support_subset_of_isClosed isClosed_closedBall hn
  have ht := tendsto_hausdorffDist_of_exclusion hμ (isCompact_closedBall _ _) hs h
    (A.cluster_in_hull hk)
  simpa only [support_spectralMeasure] using ht

theorem collinear_full_hull (hk : 1 < k)
    (hc : Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ))
    (h : (μ : Measure ℂ).support = convexHull ℝ ((A.Q k).rootSet ℂ))
    (hm : ∀ m : ℕ, (∫ z, z^m ∂(μ : Measure ℂ)) = A.moment m) :
    Tendsto A.spectralMeasure atTop (𝓝 μ) ∧
    Tendsto (fun i => hausdorffDist ((A.spectralRoots i).toFinset : Set ℂ)
      (convexHull ℝ ((A.Q k).rootSet ℂ))) atTop (𝓝 0) := by
  have hw := A.collinear_identification hk hc h.le hm
  exact ⟨hw,A.hausdorff_of_full_hull hk hw h⟩

end HeunSpectralTrees.Operator
