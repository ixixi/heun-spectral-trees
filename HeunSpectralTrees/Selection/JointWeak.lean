module

public import HeunSpectralTrees.Selection.Determinant
public import HeunSpectralTrees.Selection.Weak
public import HeunSpectralTrees.Selection.ActiveSupport

/-!
# From the branch geometry to weak convergence and the support
-/

@[expose] public noncomputable section

open Filter Topology Metric MeasureTheory Polynomial

namespace HeunSpectralTrees.Selection

variable {k : ℕ} (A : Operator k) {U : JointPoint k → ℝ}
  {D : Set (JointPoint k)} {R : ℝ} {μ : ProbabilityMeasure ℂ}

/-- The exceptional slice for the fixed leading polynomial. -/
def exceptionalSlice (D : Set (JointPoint k)) : Set ℂ := (jointPointOf A) ⁻¹' Dᶜ

theorem full_measure_slice
    (henv : ∀ w ∈ exceptionalSlice A D, (A.Q k).eval w ≠ 0 →
      FiniteEnvelopeAt (U ∘ jointPointOf A) w)
    (ha : ∀ w ∈ exceptionalSlice A D, (A.Q k).eval w ≠ 0 →
      DistinctActiveAt (U ∘ jointPointOf A) w) :
    ∀ᵐ w ∂volume, jointPointOf A w ∈ D := by
  filter_upwards [ae_no_distinct_active (U ∘ jointPointOf A),
    ae_eval_ne_zero volume A.monic.ne_zero] with w hw hq
  by_contra h
  exact hw (henv w h hq) (ha w h hq)

theorem weak_of_joint_limit
    (hR : ∀ᶠ n in atTop, ((A.spectralRoots n).toFinset : Set ℂ) ⊆ closedBall 0 R)
    (hL : TendstoLocallyUniformlyOn (normalizedDet A) U atTop D)
    (henv : ∀ w ∈ exceptionalSlice A D, (A.Q k).eval w ≠ 0 →
      FiniteEnvelopeAt (U ∘ jointPointOf A) w)
    (ha : ∀ w ∈ exceptionalSlice A D, (A.Q k).eval w ≠ 0 →
      DistinctActiveAt (U ∘ jointPointOf A) w) :
    ∃ μ : ProbabilityMeasure ℂ, Tendsto A.spectralMeasure atTop (𝓝 μ) ∧
      logKernel μ =ᵐ[volume] U ∘ jointPointOf A := by
  refine spectral_weak_of_ae_determinant A hR ?_
  filter_upwards [full_measure_slice A henv ha] with w hw
  exact determinant_limit_at A hL hw

theorem exceptional_subset_support
    (hK : IsCompact (μ : Measure ℂ).support)
    (he : logKernel μ =ᵐ[volume] U ∘ jointPointOf A)
    (henv : ∀ w ∈ exceptionalSlice A D, (A.Q k).eval w ≠ 0 →
      FiniteEnvelopeAt (U ∘ jointPointOf A) w)
    (ha : ∀ w ∈ exceptionalSlice A D, (A.Q k).eval w ≠ 0 →
      DistinctActiveAt (U ∘ jointPointOf A) w)
    (hr : ∀ w, (A.Q k).eval w = 0 →
      w ∈ closure {z ∈ exceptionalSlice A D | (A.Q k).eval z ≠ 0}) :
    exceptionalSlice A D ⊆ (μ : Measure ℂ).support := by
  have hs : {z ∈ exceptionalSlice A D | (A.Q k).eval z ≠ 0} ⊆ (μ : Measure ℂ).support :=
    fun z hz ↦ active_mem_support hK he (henv z hz.1 hz.2) (ha z hz.1 hz.2)
  intro w hw
  by_cases hq : (A.Q k).eval w = 0
  · exact closure_minimal hs Measure.isClosed_support (hr w hq)
  · exact hs ⟨hw,hq⟩

theorem exceptional_cluster
    (hne : ∀ x ∈ D, ∃ r > 0, ∀ᶠ n in atTop, ∀ y ∈ ball x r, jointDet A n y ≠ 0)
    (φ : ℕ → ℕ) (z : ℕ → ℂ) (w : ℂ) (hφ : StrictMono φ)
    (hz : ∀ i, z i ∈ (A.spectralMeasure (φ i) : Measure ℂ).support)
    (ht : Tendsto z atTop (𝓝 w)) : w ∈ exceptionalSlice A D := by
  intro hw
  obtain ⟨r,hr,hn⟩ := hne (jointPointOf A w) hw
  have ht' := ((continuous_jointPointOf A).tendsto w).comp ht
  obtain ⟨i,hi,hi'⟩ := ((hφ.tendsto_atTop.eventually hn).and
    (ht'.eventually (ball_mem_nhds _ hr))).exists
  have hroot := hz i
  rw [support_spectralMeasure] at hroot
  have hne' := hi (jointPointOf A (z i)) hi'
  rw [jointDet_at] at hne'
  exact hne' (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hroot))

theorem support_subset_exceptional
    (hw : Tendsto A.spectralMeasure atTop (𝓝 μ))
    (hne : ∀ x ∈ D, ∃ r > 0, ∀ᶠ n in atTop, ∀ y ∈ ball x r, jointDet A n y ≠ 0) :
    (μ : Measure ℂ).support ⊆ exceptionalSlice A D := by
  intro w h hw'
  obtain ⟨r,hr,hn⟩ := hne (jointPointOf A w) hw'
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
    (((continuous_jointPointOf A).tendsto w) (ball_mem_nhds _ hr))
  obtain ⟨i,hi,y,hy,hy'⟩ := (hn.and (eventually_hit_support hw h hδ)).exists
  rw [support_spectralMeasure] at hy
  have hne' := hi (jointPointOf A y) (hb (mem_ball.mpr ((dist_comm _ _).trans_lt hy')))
  rw [jointDet_at] at hne'
  exact hne' (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy))

end HeunSpectralTrees.Selection
