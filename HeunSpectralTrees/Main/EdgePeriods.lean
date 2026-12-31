module

public import HeunSpectralTrees.Main.JointTree

/-! # Relative integrals off the tree and the local density on every open edge -/

@[expose] public noncomputable section
namespace HeunSpectralTrees
open Geometry Selection Periods Polynomial MeasureTheory Filter Topology
open Metric Operator Planar Transfer Set Complex

variable {k : ℕ} (A : Operator k)

set_option maxHeartbeats 700000 in
theorem tree_periods (hk : 3 ≤ k)
    (hn : ¬ Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ))
    (hc : IsPreconnected {x ∈ oneRayDomain k | (monicPolynomial x.1).Separable})
    (hf : FullOrientation k)
    (hr : ∀ ξ, (A.Q k).eval ξ = 0 →
      ∃ d r z θ, ArmChart k (A.Q k) ξ d r z θ ∧ d = Nat.card (LocalRay k (A.Q k) ξ)) :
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
        ((volume.restrict (Ioo (-r) r)).map (edgeCurve w)).restrict (ball t d) := by
  have hk' : 1 < k := by omega
  obtain ⟨μ,V,hT,hw,_⟩ := selection_with_tree A hk hn hc hf hr
  exact ⟨μ,V,hT,hw,(fun _ ht ↦ selected_off_tree A hk' hn hc hw ht),
    fun e _ ht ↦ selected_jump A hk' hn hc hw ((edge e).ordinary_point ht)⟩

end HeunSpectralTrees
