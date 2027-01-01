module

public import HeunSpectralTrees.Selection.JointPlane
public import HeunSpectralTrees.Main.Consequences

@[expose] public section

/-! # The weak and Hausdorff limits and the reconstruction formula -/

noncomputable section
namespace HeunSpectralTrees
open Geometry Selection Periods Polynomial MeasureTheory ProbabilityTheory Filter Topology
open Bornology Metric Operator Set
variable {k : ℕ} (A : Operator k)

theorem spectral_limit (hk : 1 < k)
    (hm : ∀ z, (A.Q k).rootMultiplicity z < k) :
    ∃ μ : ProbabilityMeasure ℂ, Tendsto A.spectralMeasure atTop (𝓝 μ) ∧
      logKernel μ =ᵐ[volume] (fun t => metricHeight k (A.Q k) t - heightConstant k) ∧
      (μ : Measure ℂ).support = spectralTree k (A.Q k) ∧
      IsCompact (spectralTree k (A.Q k)) ∧
      Tendsto (fun i => hausdorffDist ((A.spectralRoots i).toFinset : Set ℂ)
        (spectralTree k (A.Q k))) atTop (𝓝 0) ∧
      admissible k (A.Q k) μ ∧
      auxiliaryLocus k (A.Q k) = spectralTree k (A.Q k) ∧
      (μ : Measure ℂ).support ⊆ convexHull ℝ ((A.Q k).rootSet ℂ) :=
  limit_from_multiplicity A hk hm (joint_connected hk)

theorem spectral_selection (hk : 1 < k)
    (hn : ¬ Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ)) :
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
        ∀ᶠ z in cobounded ℂ, cauchy ν z = cauchy μ z :=
  spectral_consequences A hk hn (joint_connected hk)

end HeunSpectralTrees
