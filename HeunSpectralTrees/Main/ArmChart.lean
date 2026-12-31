module

public import HeunSpectralTrees.Geometry.Incidence
public import HeunSpectralTrees.Geometry.TerminalDirection
public import HeunSpectralTrees.Selection.RankRows

/-! # Oriented half-arcs at either type of vertex -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Selection Set Filter Complex Polynomial
open scoped Topology Function Real

/-- The first ray wins on the left, the second on the right. -/
structure OrientedPair (k : ℕ) (Q : ℂ[X]) (t v : ℂ) (γ δ : ℝ → ℂ) : Prop where
  regular : Q.eval t ≠ 0
  left : IsShortestRay k Q t γ
  right : IsShortestRay k Q t δ
  exhaust : ∀ η, IsShortestRay k Q t η → η = γ ∨ η = δ
  negative : ((rayMoment γ t - rayMoment δ t)/(k:ℂ)*v).im < 0

/-- A local star with a lift of the limiting terminal angles, measured in turns. -/
structure ArmChart (k : ℕ) (Q : ℂ[X]) (ξ : ℂ) (d : ℕ) (r : ℝ)
    (z : Fin d → ℝ → ℂ) (θ : ℕ → ℝ) : Prop where
  degree_pos : 0 < d
  radius_pos : 0 < r
  start : ∀ i, z i 0 = ξ
  continuous : ∀ i, ContinuousOn (z i) (Ico 0 r)
  analytic : ∀ i, ∀ x ∈ Ioo (0:ℝ) r, AnalyticAt ℝ (z i) x
  injective : ∀ i, InjOn (z i) (Ico 0 r)
  disjoint : Pairwise (Disjoint on (fun i ↦ z i '' Ioo 0 r))
  covers : ∀ s ∈ Ioo (0:ℝ) r, ∀ᶠ w in 𝓝 ξ, w ∈ spectralTree k Q → w ≠ ξ →
    ∃ i, w ∈ z i '' Ioo 0 s
  pairs : ∀ i, ∃ γ δ : ℝ → ℝ → ℂ,
    (∀ x ∈ Ioo (0:ℝ) r, OrientedPair k Q (z i x) (deriv (z i) x) (γ x) (δ x)) ∧
    ∀ g : ℝ → ℝ, (∀ x ∈ Ioo (0:ℝ) r, g x ∈ Ioo (0:ℝ) 1 ∧
      phase (2*π*g x) = terminalDirection (γ x) / terminalDirection (δ x)) →
      Tendsto g (𝓝[>] 0) (𝓝 (turnLift d θ (i.val+1) - turnLift d θ i.val)) ∨
      Tendsto g (𝓝[>] 0) (𝓝 0)

end HeunSpectralTrees.Planar
