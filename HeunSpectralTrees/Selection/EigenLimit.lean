module

public import HeunSpectralTrees.Selection.EigenSequence
public import HeunSpectralTrees.Selection.Pointwise
public import HeunSpectralTrees.Selection.AELimits
public import HeunSpectralTrees.Selection.LogUniqueness

/-!
# From spectral points to the auxiliary Cauchy-transform equation

The limiting equation is written without division, so the moving parameter
is allowed to be a zero of the limiting leading polynomial.
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology Metric

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {A : ℕ → Operator k} {B : Operator k} {N : ℕ → ℕ}
    {t : ℕ → ℂ} {w : ℂ} {S : ℕ → ℂ[X]}

/-- Identification along any simultaneous weakly convergent subsequence. -/
theorem identify_jet_limits {σ : ℕ → ProbabilityMeasure ℂ}
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    (he : ∀ᶠ i in atTop, (A i).differential (S i) =
      (A i).lambda (S i).natDegree • ((X - C (t i)) * S i))
    (ha : ∀ j ∈ Finset.Icc 1 k, ∀ l ≤ j+1,
      Tendsto (fun i ↦ ((A i).Q j).coeff l) atTop (𝓝 ((B.Q j).coeff l)))
    (ht : Tendsto t atTop (𝓝 w))
    (hw : ∀ j ≤ k, Tendsto (fun i ↦ zeroMeasure (jet (S i) j)) atTop (𝓝 (σ j))) :
    (∀ j ≤ k, σ j = σ 0) ∧
    ∀ᵐ z ∂volume, (B.Q k).eval z * cauchy (σ 0) z ^ k = z-w := by
  obtain ⟨R,hR⟩ := roots_eventually_bounded hd he ha
  have hm (j : ℕ) (hj : j ≤ k) :=
    concentration_of_convergence (hw j hj) (jet_concentration hd hR j)
  obtain ⟨φ,hφ,hc,hu⟩ := ae_kernel_subsequence
    (μs := fun i j ↦ zeroMeasure (jet (S i) j)) hw hm (fun j _ ↦ jet_concentration hd hR j)
  have hφ' := hφ.tendsto_atTop
  have hp := ae_product_and_logKernel_eq (A := A ∘ φ) (S := S ∘ φ) (t := t ∘ φ)
    (B := B) (σ := σ) (hd.comp hφ') (hφ'.eventually he)
    (fun j hj l hl ↦ (ha j hj l hl).comp hφ') ((lambda_normalized hd ha).comp hφ')
    (ht.comp hφ') hc hu
  have hid (j : ℕ) (hj : j ≤ k) : σ j = σ 0 :=
    eq_of_ae_logKernel_eq (hm j hj) (hm 0 (Nat.zero_le _)) (hp.mono fun _ h ↦ h.2 j hj)
  exact ⟨hid,ae_power_of_ae_product (σ := σ) (hp.mono fun _ h ↦ h.1)
    (fun j hj ↦ hid j hj.le)⟩

theorem eigen_subsequence
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    (he : ∀ᶠ i in atTop, (A i).differential (S i) =
      (A i).lambda (S i).natDegree • ((X - C (t i)) * S i))
    (ha : ∀ j ∈ Finset.Icc 1 k, ∀ l ≤ j+1,
      Tendsto (fun i ↦ ((A i).Q j).coeff l) atTop (𝓝 ((B.Q j).coeff l)))
    (ht : Tendsto t atTop (𝓝 w)) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure ℂ), StrictMono φ ∧
      (∀ j ≤ k, Tendsto (fun i ↦ zeroMeasure (jet (S (φ i)) j)) atTop (𝓝 μ)) ∧
      (μ : Measure ℂ).support ⊆ convexHull ℝ ((B.Q k).rootSet ℂ) ∧
      ∀ᵐ z ∂volume, (B.Q k).eval z * cauchy μ z ^ k = z-w := by
  obtain ⟨φ,σ,hφ,hσ⟩ := joint_jet_subsequence hd he ha
  have hφ' := hφ.tendsto_atTop
  obtain ⟨hid,hpow⟩ := identify_jet_limits (A := A ∘ φ) (S := S ∘ φ) (t := t ∘ φ)
    (B := B) (σ := σ) (hd.comp hφ') (hφ'.eventually he)
    (fun j hj l hl ↦ (ha j hj l hl).comp hφ') (ht.comp hφ') (fun j hj ↦ (hσ j hj).1)
  refine ⟨φ,σ 0,hφ,?_,(hσ 0 (Nat.zero_le _)).2,hpow⟩
  intro j hj
  simpa only [hid j hj] using (hσ j hj).1

/-- No assumption here on eigenvectors, convergence of root measures,
nonvanishing of a transform or existence of an auxiliary probability. -/
theorem auxiliary_of_spectral_sequence
    (hN : Tendsto N atTop atTop)
    (ha : ∀ j ∈ Finset.Icc 1 k, ∀ l ≤ j+1,
      Tendsto (fun i ↦ ((A i).Q j).coeff l) atTop (𝓝 ((B.Q j).coeff l)))
    (hs : ∀ᶠ i in atTop, ((A i).matrix (N i)).charpoly.IsRoot (t i))
    (ht : Tendsto t atTop (𝓝 w)) :
    ∃ μ : ProbabilityMeasure ℂ,
      (μ : Measure ℂ).support ⊆ convexHull ℝ ((B.Q k).rootSet ℂ) ∧
      ∀ᵐ z ∂volume, (B.Q k).eval z * cauchy μ z ^ k = z-w := by
  obtain ⟨p,hp,he⟩ := exists_eigen_sequence hN ha hs
  have hd : Tendsto (fun i ↦ (p i).natDegree) atTop atTop := hN.congr' (EventuallyEq.symm hp)
  obtain ⟨_,μ,_,_,hsupp,hpow⟩ := eigen_subsequence hd he ha ht
  exact ⟨μ,hsupp,hpow⟩

theorem tendsto_jet_of_auxiliary_unique {μ : ProbabilityMeasure ℂ}
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    (he : ∀ᶠ i in atTop, (A i).differential (S i) =
      (A i).lambda (S i).natDegree • ((X - C (t i)) * S i))
    (ha : ∀ j ∈ Finset.Icc 1 k, ∀ l ≤ j+1,
      Tendsto (fun i ↦ ((A i).Q j).coeff l) atTop (𝓝 ((B.Q j).coeff l)))
    (ht : Tendsto t atTop (𝓝 w))
    (hu : ∀ ν : ProbabilityMeasure ℂ, (ν : Measure ℂ).support ⊆
      convexHull ℝ ((B.Q k).rootSet ℂ) →
      (∀ᵐ z ∂volume, (B.Q k).eval z * cauchy ν z ^ k = z-w) → ν = μ)
    {j : ℕ} (hj : j ≤ k) :
    Tendsto (fun i ↦ zeroMeasure (jet (S i) j)) atTop (𝓝 μ) := by
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  obtain ⟨ψ,ν,_,hw,hsupp,hpow⟩ := eigen_subsequence (A := A ∘ φ) (S := S ∘ φ)
    (t := t ∘ φ) (B := B) (hd.comp hφ) (hφ.eventually he)
    (fun j hj l hl ↦ (ha j hj l hl).comp hφ) (ht.comp hφ)
  rw [← hu ν hsupp hpow]
  exact ⟨ψ,hw j hj⟩

end HeunSpectralTrees.Selection
