module

public import HeunSpectralTrees.Selection.ChartIdentity
public import HeunSpectralTrees.Selection.Counting
public import HeunSpectralTrees.Periods.MassPeriod

/-!
# The limiting period and the zero count for every fixed derivative
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open MeasureTheory HeunSpectralTrees.Periods
open scoped Real Classical

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {μ : ProbabilityMeasure ℂ}
    {A : ℕ → Operator k} {B : Operator k} {w : ℕ → ℂ} {S : ℕ → ℂ[X]}

theorem stieltjes_counts (hm : ∀ z : ℂ, (B.Q k).rootMultiplicity z < k)
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    (he : ∀ᶠ i in atTop, (A i).differential (S i) =
      (A i).lambda (S i).natDegree • ((X - C (w i)) * S i))
    (ha : ∀ j ∈ Finset.Icc 1 k, ∀ l ≤ j+1,
      Tendsto (fun i ↦ ((A i).Q j).coeff l) atTop (𝓝 ((B.Q j).coeff l)))
    (ht : Tendsto w atTop (𝓝 t)) :
    ∃ μ : ProbabilityMeasure ℂ, IsCompact (μ : Measure ℂ).support ∧
      (μ : Measure ℂ).support ⊆ convexHull ℝ ((B.Q k).rootSet ℂ) ∧
      (∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/(B.Q k).eval z) ∧
      (∀ j ≤ k, Tendsto (fun i ↦ zeroMeasure (jet (S i) j)) atTop (𝓝 μ)) ∧
      (∀ ν : ProbabilityMeasure ℂ, IsCompact (ν : Measure ℂ).support →
        (∀ᵐ z ∂volume, cauchy ν z ^ k = (z-t)/(B.Q k).eval z) → ν = μ) ∧
      (∀ᶠ L in atTop, ∀ z, logKernel μ z =
        if endRadius (B.Q k) t ≤ ‖z‖ ∧ L < endHeight k (B.Q k) t z
        then endHeight k (B.Q k) t z
        else L - distanceTo k (B.Q k) t z (highLevel k (B.Q k) t L)) ∧
      ∀ γ δ : ℝ → ℂ, IsShortestRay k (B.Q k) t γ → IsShortestRay k (B.Q k) t δ →
        γ ≠ δ → (B.Q k).eval t ≠ 0 →
        (∀ l ≤ k, Tendsto (fun i ↦ ((jet (S i) l).roots.countP
          (· ∈ openSector γ δ) : ℝ) / (((S i).natDegree - l : ℕ) : ℝ)) atTop
            (𝓝 (sectorFraction γ δ μ))) ∧
        sectorFraction γ δ μ = sectorAngle γ δ / (2*π) ∧
        ∀ᶠ s in atTop, (∃ Z, SectorCycle k (B.Q k) t γ δ Z s) ∧
          ∀ Z, SectorCycle k (B.Q k) t γ δ Z s →
            (sectorFraction γ δ μ : ℂ) =
              sectorIntegral k (B.Q k) t γ δ Z s / (2*π*Complex.I) := by
  obtain ⟨μ,hc,hsub,hq,hw,hu⟩ := stieltjes_jet_limit hm hd he ha ht
  refine ⟨μ,hc,hsub,hq,hw,hu,auxiliary_log_distance B.pos B.degree_top B.monic hm hc hq,?_⟩
  intro γ δ hγ hδ hn ht'
  obtain ⟨hb,h₁,h₂⟩ := mass_period hγ hδ hn B.pos B.degree_top B.monic hm ht' hc hq
  exact ⟨fun l hl ↦ tendsto_jet_counts hd (hw l hl) hb,h₁,h₂⟩

end HeunSpectralTrees.Selection
