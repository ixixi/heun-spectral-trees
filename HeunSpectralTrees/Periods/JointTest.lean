module

public import HeunSpectralTrees.Main.Consequences
public import HeunSpectralTrees.Periods.StarHull
public import HeunSpectralTrees.Periods.GeneralPF
public import HeunSpectralTrees.Periods.RayCycle

/-! # Consequences of joint connectivity for the support test and the star -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Geometry Selection Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} (A : Operator k)

/-- Uniqueness ranges over finite positive measures. Neither a mass nor
a support tree is part of the admissibility condition. -/
theorem noncollinear_uniqueness (hk : 1 < k)
    (hn : ¬ Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ))
    (hc : IsPreconnected {x ∈ oneRayDomain k | (monicPolynomial x.1).Separable})
    (h : IsPreconnected (spectralTree k (A.Q k))ᶜ) :
    ∃ μ : ProbabilityMeasure ℂ, Tendsto A.spectralMeasure atTop (𝓝 μ) ∧
      (μ : Measure ℂ).support = spectralTree k (A.Q k) ∧
      auxiliaryLocus k (A.Q k) = (μ : Measure ℂ).support ∧
      (∀ ρ : Measure ℂ, admissible k (A.Q k) ρ ∧ solvesExterior k (A.Q k) ρ ↔
        ρ = (μ : Measure ℂ)) ∧
      ∀ B : ℕ → Operator k, Operator.CoefficientsTendsto B A →
        ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
        Tendsto (fun i => (B i).spectralMeasure (N i)) atTop (𝓝 μ) := by
  obtain ⟨μ, hw, _, _, _, _, _, hs, _, ht, _, hz, ha, he, hu, _⟩ :=
    spectral_consequences A hk hn hc
  obtain ⟨ν, hν, hB⟩ := uniqueness_of_locus_geometry A hk (hu.symm ▸ ht)
    (by rw [hu,hs]; exact h) (hu.symm ▸ hz)
  obtain rfl : μ = ν := Subtype.ext ((hν _).mp ⟨ha, he⟩)
  exact ⟨μ, hw, hs, hu, hν, hB⟩

theorem selected_star (hk : 3 ≤ k) (hQ : A.Q k = X^(k+1)-X)
    (hc : IsPreconnected {x ∈ oneRayDomain k | (monicPolynomial x.1).Separable})
    (h : IsPreconnected (spectralTree k (A.Q k))ᶜ) :
    spectralTree k (A.Q k) = radialStar k ∧
    (starLaw k).support = radialStar k ∧
    Tendsto A.spectralMeasure atTop (𝓝 (⟨starLaw k,star_probability (by omega)⟩ :
      ProbabilityMeasure ℂ)) ∧
    Tendsto (fun i => hausdorffDist ((A.spectralRoots i).toFinset : Set ℂ)
      (radialStar k)) atTop (𝓝 0) := by
  have hk' : 1 < k := by omega
  obtain ⟨μ, hw, hh, _, _, _, _, hs, _, _, _, hz, _⟩ :=
    spectral_consequences A hk' (star_noncollinear A hk hQ) hc
  obtain ⟨hm, hs'⟩ := star_from_selection A hk' hQ hw hs h (hs ▸ hz)
  rw [hs'] at hh
  exact ⟨hs',star_support hk', (show μ = ⟨starLaw k,star_probability hk'⟩ from
    Subtype.ext hm) ▸ hw,hh⟩

end HeunSpectralTrees.Periods
