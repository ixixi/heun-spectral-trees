module

public import HeunSpectralTrees.Main.Convergence
public import HeunSpectralTrees.Periods.CompleteJump

@[expose] public section

/-! # Periods of the spectral limit and its jump at every ordinary tie -/

noncomputable section
namespace HeunSpectralTrees
open Geometry Selection Periods Polynomial MeasureTheory ProbabilityTheory Filter Topology
open Bornology Metric Operator Set Complex
variable {k : ℕ} (A : Operator k)

theorem exterior_branch (hk : 1 < k)
    (hn : ¬ Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ))
    {μ : ProbabilityMeasure ℂ} (hμ : Tendsto A.spectralMeasure atTop (𝓝 μ))
    {t : ℂ} (ht : t ∉ spectralTree k (A.Q k)) :
    RelativeIntegral k (A.Q k) t (cauchy μ) ∧
    pfOperator k (A.Q k) (cauchy μ) t = -1/((k:ℂ)-1) ∧
    ∃ γ B, IsShortestRay k (A.Q k) t γ ∧ IntegralBranch k (A.Q k) t γ B ∧
      AnalyticAt ℂ B t ∧
      (∀ᶠ s in 𝓝 t, cauchy μ s = -deriv B s ∧ metricHeight k (A.Q k) s = -(B s).re) :=
  selected_off_tree A hk hn (joint_connected hk) hμ ht

theorem spectral_jump (hk : 1 < k)
    (hn : ¬ Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ))
    {μ : ProbabilityMeasure ℂ} (hμ : Tendsto A.spectralMeasure atTop (𝓝 μ))
    {t : ℂ} (ht : ordinaryPoint k (A.Q k) t) :
    ∃ γ δ B C, PairAt k (A.Q k) t γ δ ∧ TwoBranches k (A.Q k) t γ δ B C ∧
      IntegralBranch k (A.Q k) t γ B ∧ IntegralBranch k (A.Q k) t δ C ∧
      (∃ n : ℤ, PairedPeriod k (A.Q k) t (liftedAction (B-C) n) (jumpEta k B C) ∧
        (liftedAction (B-C) n t).re = 0 ∧ jumpEta k B C t ≠ 0 ∧
        (∀ᶠ s in 𝓝 t, HasDerivAt (liftedAction (B-C) n)
          (-((k:ℂ)⁻¹ * jumpEta k B C s)) s ∧ pfOperator k (A.Q k) (jumpEta k B C) s = 0) ∧
        (k:ℝ)⁻¹ * ‖jumpEta k B C t‖ = ‖deriv B t-deriv C t‖ ∧
        ∀ (c : ℝ → ℂ) (T : ℂ), c 0 = t → HasDerivAt c T 0 →
          (∀ᶠ s in 𝓝 (0:ℝ), c s ∈ spectralTree k (A.Q k)) → (T*jumpEta k B C t).re = 0) ∧
      (∀ᶠ z in 𝓝 t, ((B z).re < (C z).re → cauchy μ z = -deriv B z) ∧
        ((C z).re < (B z).re → cauchy μ z = -deriv C z)) ∧
    ∃ (w : ℂ → ℂ) (r d : ℝ), 0 < r ∧ 0 < d ∧ w 0 = t ∧
      AnalyticOnNhd ℂ w (ball 0 r) ∧ LeftInvOn (actionChart B C t) w (ball 0 r) ∧
      (∀ u ∈ Ioo (-r) r, (B (edgeCurve w u)-C (edgeCurve w u)).re = 0 ∧
        (B (edgeCurve w u)-C (edgeCurve w u)).im = (B t-C t).im + u ∧
        (deriv B (edgeCurve w u) - deriv C (edgeCurve w u)) * deriv (edgeCurve w) u = I ∧
        ‖deriv B (edgeCurve w u) - deriv C (edgeCurve w u)‖ * ‖deriv (edgeCurve w) u‖ = 1 ∧
        let D := deriv B (edgeCurve w u) - deriv C (edgeCurve w u)
        let V := deriv (edgeCurve w) u
        let T := V / (‖V‖:ℂ)
        0 < ‖D‖ ∧ ‖T‖ = 1 ∧ D*T = I*(‖D‖:ℂ) ∧ (D*(I*T)).re < 0) ∧
      (ENNReal.ofReal (2*Real.pi) • (μ : Measure ℂ)).restrict (ball t d) =
        ((volume.restrict (Ioo (-r) r)).map (edgeCurve w)).restrict (ball t d) :=
  complete_jump A hk hn (joint_connected hk) hμ ht

end HeunSpectralTrees
