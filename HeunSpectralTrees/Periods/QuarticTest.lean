module

public import HeunSpectralTrees.Periods.JointTest

/-! # Equation (25) of Shapiro in the admissible class -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Geometry Selection Polynomial MeasureTheory Filter Bornology Set
open scoped Topology

theorem quartic_uniqueness (A : Operator 3)
    (hn : ¬ Collinear ℝ ((A.Q 3).roots.toFinset : Set ℂ))
    (hc : IsPreconnected {x ∈ oneRayDomain 3 | (monicPolynomial x.1).Separable})
    (h : IsPreconnected (spectralTree 3 (A.Q 3))ᶜ) :
    let Q := A.Q 3
    ∃ μ : ProbabilityMeasure ℂ, Tendsto A.spectralMeasure atTop (𝓝 μ) ∧
      ∀ ρ : Measure ℂ, let F := cauchy ρ;
        (IsFiniteMeasure ρ ∧ IsCompact ρ.support ∧
          (∀ t ∈ ρ.support, Q.eval t ≠ 0 → ∃ σ : ProbabilityMeasure ℂ,
            IsCompact (σ : Measure ℂ).support ∧
            ∀ᵐ z ∂volume, cauchy σ z ^ 3 = (z-t) / Q.eval z) ∧
          (∀ᶠ t in cobounded ℂ,
            81 * Q.eval t * iteratedDeriv 3 F t +
            162 * Q.derivative.eval t * iteratedDeriv 2 F t +
            90 * Q.derivative.derivative.eval t * deriv F t +
            10 * Q.derivative.derivative.derivative.eval t * F t + 30 = 0)) ↔
            ρ = (μ : Measure ℂ) := by
  intro Q
  obtain ⟨μ,hw,_,_,hu,_⟩ := noncollinear_uniqueness A (by decide) hn hc h
  refine ⟨μ,hw,fun ρ => ?_⟩
  have hρ := hu ρ
  rw [solvesExterior_three,admissible,and_assoc,and_assoc] at hρ
  exact hρ

end HeunSpectralTrees.Periods
