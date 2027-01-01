module

public import HeunSpectralTrees.Main.SpectralHeight
public import HeunSpectralTrees.Main.ExteriorBranch
public import HeunSpectralTrees.Main.SimpleLeaves
public import HeunSpectralTrees.Main.EdgePeriods
public import HeunSpectralTrees.Geometry.RootChart
public import HeunSpectralTrees.Finite.FullOrientation

@[expose] public section

/-! # The spectral tree and the three problems -/

noncomputable section
namespace HeunSpectralTrees
open Geometry Selection Periods Polynomial MeasureTheory ProbabilityTheory Filter Topology
open Bornology Metric Operator Planar Transfer Set
variable {k : ℕ} (A : Operator k)

/-- Weak and Hausdorff limits, tree structure and uniqueness in the admissible class. -/
theorem spectral_tree (hk : 3 ≤ k)
    (hn : ¬ Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ)) :
    ∃ μ : ProbabilityMeasure ℂ, ∃ V : Set ℂ, EmbeddedTree k (A.Q k) μ V ∧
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
      (∀ ρ : Measure ℂ, admissible k (A.Q k) ρ ∧ solvesExterior k (A.Q k) ρ ↔
        ρ = (μ : Measure ℂ)) ∧
      (∀ B : ℕ → Operator k, CoefficientsTendsto B A →
        ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
        Tendsto (fun i => (B i).spectralMeasure (N i)) atTop (𝓝 μ)) ∧
      ∃ ν : ProbabilityMeasure ℂ, ν ≠ μ ∧ (ν : Measure ℂ).support =
        convexHull ℝ ((A.Q k).rootSet ℂ) ∧ (ν : Measure ℂ) ≪ volume ∧
        solvesExterior k (A.Q k) ν ∧
        ∀ᶠ z in cobounded ℂ, cauchy ν z = cauchy μ z :=
  selection_with_tree A hk hn (joint_connected (by omega)) (Finite.full_orientation hk)
    (root_chart (by omega) A.degree_top A.monic (multiplicity_lt_order A.degree_top hn))

theorem connected_exterior (hk : 3 ≤ k)
    (hn : ¬ Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ)) :
    IsPreconnected (spectralTree k (A.Q k))ᶜ := by
  obtain ⟨_,_,h,_⟩ := spectral_tree A hk hn
  exact h.complement

open Complex in
theorem periods_on_tree (hk : 3 ≤ k)
    (hn : ¬ Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ)) :
    ∃ μ : ProbabilityMeasure ℂ, ∃ V : Set ℂ, EmbeddedTree k (A.Q k) μ V ∧
    Tendsto A.spectralMeasure atTop (𝓝 μ) ∧
    (∀ t ∉ spectralTree k (A.Q k), RelativeIntegral k (A.Q k) t (cauchy μ) ∧
    pfOperator k (A.Q k) (cauchy μ) t = -1/((k:ℂ)-1) ∧
    ∃ γ B, IsShortestRay k (A.Q k) t γ ∧ IntegralBranch k (A.Q k) t γ B ∧
      AnalyticAt ℂ B t ∧
      (∀ᶠ s in 𝓝 t, cauchy μ s = -deriv B s ∧ metricHeight k (A.Q k) s = -(B s).re)) ∧
    ∀ e : edgeSet k (A.Q k) μ V, ∀ t ∈ e.val,
    ∃ γ δ B C, PairAt k (A.Q k) t γ δ ∧ TwoBranches k (A.Q k) t γ δ B C ∧
      IntegralBranch k (A.Q k) t γ B ∧ IntegralBranch k (A.Q k) t δ C ∧
      IntegralPeriod k (A.Q k) t (fun s => (k:ℂ)*(deriv C s - deriv B s)) ∧
      (∀ᶠ z in 𝓝 t, ((B z).re < (C z).re → cauchy μ z = -deriv B z) ∧
        ((C z).re < (B z).re → cauchy μ z = -deriv C z)) ∧
    ∃ (w : ℂ → ℂ) (r d : ℝ), 0 < r ∧ 0 < d ∧ w 0 = t ∧
      AnalyticOnNhd ℂ w (ball 0 r) ∧ LeftInvOn (actionChart B C t) w (ball 0 r) ∧
      (∀ u ∈ Ioo (-r) r, (B (edgeCurve w u)-C (edgeCurve w u)).re = 0 ∧
        (B (edgeCurve w u)-C (edgeCurve w u)).im = (B t-C t).im + u ∧
        (deriv B (edgeCurve w u) - deriv C (edgeCurve w u)) * deriv (edgeCurve w) u = I ∧
        ‖deriv B (edgeCurve w u) - deriv C (edgeCurve w u)‖ * ‖deriv (edgeCurve w) u‖ = 1) ∧
      (ENNReal.ofReal (2*Real.pi) • (μ : Measure ℂ)).restrict (ball t d) =
        ((volume.restrict (Ioo (-r) r)).map (edgeCurve w)).restrict (ball t d) :=
  tree_periods A hk hn (joint_connected (by omega)) (Finite.full_orientation hk)
    (root_chart (by omega) A.degree_top A.monic (multiplicity_lt_order A.degree_top hn))

end HeunSpectralTrees
