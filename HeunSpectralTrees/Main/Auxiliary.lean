module

public import HeunSpectralTrees.Main.SpectralHeight
public import HeunSpectralTrees.Selection.ChartIdentity

@[expose] public section

/-! # A two-sided auxiliary test, including the distributional witness -/

noncomputable section
namespace HeunSpectralTrees
open Selection Geometry Periods MeasureTheory Polynomial Filter Metric
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ}

theorem exists_operator (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) :
    ∃ A : Operator k, A.Q k = Q := by
  let A : Operator k := ⟨fun i => if i = k then Q else 0,hk,
    fun i _ => by split <;> simp_all only [natDegree_zero,le_refl,Nat.zero_le],
    by simpa only [ite_true] using hd, by simpa only [ite_true] using hQ⟩
  exact ⟨A, by simp [A]⟩

theorem auxiliary_criterion (hk : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0) :
    admitsAuxiliary k Q t ↔ IsTie k Q t := by
  obtain ⟨A,rfl⟩ := exists_operator (by omega : 0 < k) hd hQ
  obtain ⟨_,_,_,_,_,_,_,he,_⟩ := spectral_limit A hk hm
  have h : t ∈ auxiliaryLocus k (A.Q k) ↔ t ∈ spectralTree k (A.Q k) := by rw [he]
  have hne : t ∉ (A.Q k).roots.toFinset := fun hh =>
    ht ((mem_roots hQ.ne_zero).mp (Multiset.mem_toFinset.mp hh))
  simpa [auxiliaryLocus,spectralTree,hne,ht] using h

def levelPotential (k : ℕ) (Q : ℂ[X]) (t : ℂ) (L : ℝ) (z : ℂ) : ℝ :=
  if endRadius Q t ≤ ‖z‖ ∧ L < endHeight k Q t z then endHeight k Q t z
  else L - distanceTo k Q t z (highLevel k Q t L)

theorem auxiliary_witness (hk : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0) (hh : IsTie k Q t) :
    ∃! σ : ProbabilityMeasure ℂ, IsCompact (σ : Measure ℂ).support ∧
      (∀ᵐ z ∂volume, cauchy σ z ^ k = (z-t)/Q.eval z) ∧
      ∀ᶠ L in atTop, logKernel σ = levelPotential k Q t L ∧
        ∀ p : ℂ → ℝ, HasCompactSupport p → ContDiff ℝ 2 p →
        (∫ z, levelPotential k Q t L z * testLaplacian p z) =
          2*π * ∫ z, p z ∂(σ : Measure ℂ) := by
  obtain ⟨σ,hs,he⟩ := (auxiliary_criterion hk hd hQ hm ht).mpr hh
  have h₀ : 0 < k := by omega
  refine ⟨σ,⟨hs,he,?_⟩,fun ν hν => auxiliary_unique h₀ hd hQ hm hν.1 hν.2.1 hs he⟩
  filter_upwards [auxiliary_log_distance h₀ hd hQ hm hs (t := t) he] with L hL
  have h : logKernel σ = levelPotential k Q t L := funext hL
  refine ⟨h,?_⟩
  intro p hc hp
  simpa only [← h,add_zero] using potential_laplacian hs 0 hc hp

end HeunSpectralTrees
