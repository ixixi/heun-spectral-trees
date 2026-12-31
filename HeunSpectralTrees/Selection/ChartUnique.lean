module

public import HeunSpectralTrees.Selection.ChartAdmission
public import HeunSpectralTrees.Selection.ChartAE
public import HeunSpectralTrees.Selection.Test

/-!
# Uniqueness at all parameter values and convergence of all fixed jets
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {μ ν : ProbabilityMeasure ℂ}

/-- Compactly supported solutions have identical normalized potentials even
when the moving point is a multiple leading root. -/
theorem auxiliary_unique (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hμ : IsCompact (μ : Measure ℂ).support)
    (heμ : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z)
    (hν : IsCompact (ν : Measure ℂ).support)
    (heν : ∀ᵐ z ∂volume, cauchy ν z ^ k = (z-t)/Q.eval z) :
    μ = ν := by
  have hpot : auxiliaryPotential μ = auxiliaryPotential ν := by
    funext x
    obtain ⟨L,h₁,h₂⟩ := ((auxiliary_level_cost hk hd hQ hm hμ heμ x).and
      (auxiliary_level_cost hk hd hQ hm hν heν x)).exists
    linarith
  obtain ⟨R,hR⟩ := (hμ.union hν).exists_bound_of_continuousOn continuous_id.continuousOn
  apply eq_of_ae_logKernel_eq (R := R)
  · change ∀ᵐ x ∂(μ : Measure ℂ), x ∈ closedBall 0 R
    filter_upwards [(μ : Measure ℂ).support_mem_ae] with x hx
    rw [mem_closedBall,dist_zero_right]
    exact hR x (Or.inl hx)
  · change ∀ᵐ x ∂(ν : Measure ℂ), x ∈ closedBall 0 R
    filter_upwards [(ν : Measure ℂ).support_mem_ae] with x hx
    rw [mem_closedBall,dist_zero_right]
    exact hR x (Or.inr hx)
  · have hae := auxiliaryPotential_ae hk hd hm hμ heμ
    rw [hpot] at hae
    exact hae.trans (auxiliaryPotential_ae hk hd hm hν heν).symm

variable {A : ℕ → Operator k} {B : Operator k} {w : ℕ → ℂ} {S : ℕ → ℂ[X]}

/-- The same measure is the weak limit for the eigenpolynomials and all
derivatives through order k. The coefficients may vary. -/
theorem stieltjes_jet_limit (hm : ∀ z : ℂ, (B.Q k).rootMultiplicity z < k)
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
      ∀ ν : ProbabilityMeasure ℂ, IsCompact (ν : Measure ℂ).support →
        (∀ᵐ z ∂volume, cauchy ν z ^ k = (z-t)/(B.Q k).eval z) → ν = μ := by
  obtain ⟨_,μ,_,_,hsub,hpow⟩ := eigen_subsequence hd he ha ht
  have hc := ((B.Q k).rootSet_finite ℂ).isCompact_convexHull ℝ
  have hs := hc.of_isClosed_subset Measure.isClosed_support hsub
  have heμ := (auxiliary_equation_iff B.monic.ne_zero).mp hpow
  have hu (ν : ProbabilityMeasure ℂ) (hν : IsCompact (ν : Measure ℂ).support)
      (heν : ∀ᵐ z ∂volume, cauchy ν z ^ k = (z-t)/(B.Q k).eval z) : ν = μ :=
    auxiliary_unique B.pos B.degree_top B.monic hm hν heν hs heμ
  refine ⟨μ,hs,hsub,heμ,fun j hj ↦ ?_,hu⟩
  apply tendsto_jet_of_auxiliary_unique hd he ha ht _ hj
  exact fun ν hν heν ↦ hu ν (hc.of_isClosed_subset Measure.isClosed_support hν)
    ((auxiliary_equation_iff B.monic.ne_zero).mp heν)

end HeunSpectralTrees.Selection
