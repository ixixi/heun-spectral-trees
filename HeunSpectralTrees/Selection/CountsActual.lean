module

public import HeunSpectralTrees.Selection.CountsBranch

/-!
# Actual moving-boundary counts along arbitrary convergent sequences of eigenvalues
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open MeasureTheory HeunSpectralTrees.Periods
open scoped Real Classical

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {μ : ProbabilityMeasure ℂ}

variable {B : Operator k}

/-- Choose two continued boundary rays before choosing the eigenpolynomials.
There is no minimization assumption on either continued boundary. -/
theorem moving_stieltjes_counts (hm : ∀ z : ℂ, (B.Q k).rootMultiplicity z < k)
    (hq : (B.Q k).eval t ≠ 0)
    (hγ : IsShortestRay k (B.Q k) t γ) (hδ : IsShortestRay k (B.Q k) t δ) (hne : γ ≠ δ) :
    ∃ (ξ : Fin (k+1) → ℂ) (V W : Marked k → ℝ → ℂ),
      rootPolynomial ξ = B.Q k ∧ MovingPair (ξ,t) γ δ V W ∧
      (∀ K : Set ℂ, IsCompact K → Disjoint K (range γ ∪ range δ) →
        ∀ᶠ q in 𝓝 (ξ,t), ∀ z ∈ K, z ∈ openSector (V q) (W q) ↔ z ∈ openSector γ δ) ∧
      ∀ (A : ℕ → Operator k) (w : ℕ → ℂ) (S : ℕ → ℂ[X]),
        Tendsto (fun i ↦ (S i).natDegree) atTop atTop →
        (∀ᶠ i in atTop, (A i).differential (S i) =
          (A i).lambda (S i).natDegree • ((X - C (w i)) * S i)) →
        (∀ j ∈ Finset.Icc 1 k, ∀ l ≤ j+1,
          Tendsto (fun i ↦ ((A i).Q j).coeff l) atTop (𝓝 ((B.Q j).coeff l))) →
        Tendsto w atTop (𝓝 t) →
        ∃ σ : ProbabilityMeasure ℂ, IsCompact (σ : Measure ℂ).support ∧
          (∀ᵐ z ∂volume, cauchy σ z ^ k = (z-t)/(B.Q k).eval z) ∧
          sectorFraction γ δ σ = sectorAngle γ δ / (2*π) ∧
          ∀ l ≤ k, Tendsto (fun i ↦ ((jet (S i) l).roots.countP
            (· ∈ openSector (V (ξ,w i)) (W (ξ,w i))) : ℝ) /
              (((S i).natDegree - l : ℕ) : ℝ)) atTop (𝓝 (sectorFraction γ δ σ)) := by

  obtain ⟨ξ,hξ⟩ := exists_root_labels B.degree_top
  have hQ := rootPolynomial_of_monic B.monic hξ
  have hr : ∃ V W, MovingPair (ξ,t) γ δ V W := by
    apply moving_pair B.pos
    · simpa only [hQ] using hm
    · simpa only [hQ] using hq
    · change IsShortestRay k (rootPolynomial ξ) t γ
      rwa [hQ]
    · change IsShortestRay k (rootPolynomial ξ) t δ
      rwa [hQ]
    exact hne
  obtain ⟨V,W,h⟩ := hr
  obtain ⟨a,ha⟩ := h.2.2.1
  obtain ⟨b,hb⟩ := h.2.2.2.1
  refine ⟨ξ,V,W,hQ,h,fun _ hc hs ↦ ha.compact_agree hb hγ hδ hne B.pos B.degree_top
    B.monic hm hc hs,?_⟩
  intro A w S hd he hc ht
  obtain ⟨σ,hs,_,hσ,hw,_,_,hcount⟩ := stieltjes_counts hm hd he hc ht
  refine ⟨σ,hs,hσ,(hcount γ δ hγ hδ hne hq).2.1,?_⟩
  intro l hl
  exact ha.count_limit hb hγ hδ hne B.pos B.degree_top B.monic hm hs hσ hd (hw l hl)
    (tendsto_const_nhds.prodMk_nhds ht)

end HeunSpectralTrees.Selection
