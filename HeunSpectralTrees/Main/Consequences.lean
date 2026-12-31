module

public import HeunSpectralTrees.Main.EnvelopeDimension
public import HeunSpectralTrees.Main.Normalize
public import HeunSpectralTrees.Periods.Plane

/-! # The spectral, exterior and moment conclusions of the selection argument -/
@[expose] public noncomputable section
namespace HeunSpectralTrees
open Geometry Selection Periods Polynomial MeasureTheory ProbabilityTheory Filter Topology
open Bornology Metric Operator

variable {k : ℕ} (A : Operator k)

/-- The remaining joint connectivity and separation statements
are displayed as hypotheses. In particular, the support is the locus of
shortest rays for the original metric. -/
theorem spectral_consequences (hk : 1 < k)
    (hn : ¬ Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ))
    (hc : IsPreconnected {x ∈ oneRayDomain k | (monicPolynomial x.1).Separable})
    (ha : ∀ w ∈ spectralTree k (A.Q k), (A.Q k).eval w ≠ 0 →
      DistinctActiveAt (fun t => metricHeight k (A.Q k) t - heightConstant k) w) :
    ∃ μ : ProbabilityMeasure ℂ,
      Tendsto A.spectralMeasure atTop (𝓝 μ) ∧
      Tendsto (fun i => hausdorffDist ((A.spectralRoots i).toFinset : Set ℂ)
        (spectralTree k (A.Q k))) atTop (𝓝 0) ∧
      logKernel μ = (fun t => metricHeight k (A.Q k) t - heightConstant k) ∧
      Continuous (logKernel μ) ∧ NullSingletonClass (μ : Measure ℂ) ∧
      (∀ z, Integrable (fun x => Real.log ‖z-x‖) (μ : Measure ℂ)) ∧
      (μ : Measure ℂ).support = spectralTree k (A.Q k) ∧
      (μ : Measure ℂ).support ⊆ convexHull ℝ ((A.Q k).rootSet ℂ) ∧
      IsCompact (μ : Measure ℂ).support ∧ dimH (μ : Measure ℂ).support ≤ 1 ∧
      volume (μ : Measure ℂ).support = 0 ∧ admissible k (A.Q k) μ ∧
      solvesExterior k (A.Q k) μ ∧
      auxiliaryLocus k (A.Q k) = (μ : Measure ℂ).support ∧
      recoverPolynomial k (fun m => ∫ z, z^m ∂(μ : Measure ℂ)) = A.Q k ∧
      (∀ a, (A.Q k).IsRoot a → ((A.translate a).Q k).IsRoot 0 ∧
        ∃ κ : Kernel ℝ ℂ, ∃ _h : IsMarkovKernel κ, FrozenLimits (A.translate a) κ ∧
          IsCompact (κ ∘ₘ mixingMeasure).support ∧
          ∀ z : ℂ, ¬ IsBounded (connectedComponentIn
            ((μ.map (· - a) : Measure ℂ).support ∪ (κ ∘ₘ mixingMeasure).support)ᶜ z) →
            logKernel (μ.map (· - a)) z = logKernel (κ ∘ₘ mixingMeasure) z) ∧
      ∃ ν : ProbabilityMeasure ℂ, ν ≠ μ ∧ (ν : Measure ℂ).support =
        convexHull ℝ ((A.Q k).rootSet ℂ) ∧ (ν : Measure ℂ) ≪ volume ∧
        solvesExterior k (A.Q k) ν ∧
        ∀ᶠ z in cobounded ℂ, cauchy ν z = cauchy μ z := by
  obtain ⟨μ,hw,hpot,hs,hK,hhaus,had,haux,hsu⟩ := limit_from_geometry A hk hn hc ha
  have hm := multiplicity_lt_order A.degree_top hn
  have hK' : IsCompact (μ : Measure ℂ).support := hs ▸ hK
  obtain ⟨he,hi,h0,hu⟩ := spectral_height_identity A hm hK' hpot
  have hdim := spectral_tree_dimension A hm ha
  have hz := area_zero_of_separation A hm ha
  rw [← hs] at hz hdim haux
  exact ⟨μ,hw,hhaus,he,hu,h0,hi,hs,hsu,hK',hdim,hz,had,weak_limit_solves A hk hw,haux,
    recovery_from_limit A hw,(fun a h => A.normalized_frozen_comparison a hk h hw),
    second_solution_of_null_support A hk hn hw hz⟩

end HeunSpectralTrees
