module

public import HeunSpectralTrees.Main.Mother
public import HeunSpectralTrees.Main.FrozenTrace
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # Weak limits of the frozen Toeplitz sections -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Filter Topology MeasureTheory Metric Polynomial
open scoped ENNReal

variable {k : ℕ} (A : Operator k) (τ : ℂ)

theorem frozen_root_le (n : ℕ) {t : ℂ} (ht : (A.frozen τ n).charpoly.IsRoot t) :
    ‖t‖ ≤ A.rowBound τ := by
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at ht
  obtain ⟨v,hv⟩ := ht.exists_hasEigenvector
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖)
    Finset.univ_nonempty
  have hp : 0 < ‖v i‖ := by
    by_contra! h
    apply hv.2
    funext j
    exact norm_le_zero_iff.mp ((hi j (Finset.mem_univ j)).trans h)
  have he := congrFun hv.apply_eq_smul i
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, frozen_row] at he
  apply le_of_mul_le_mul_right _ hp
  rw [← norm_mul, ← he, rowBound, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [truncateSite]
  split
  · exact hi _ (Finset.mem_univ _)
  · rw [norm_zero]; exact hp.le

def frozenMeasure (n : ℕ) : ProbabilityMeasure ℂ :=
  ⟨((n : ℝ≥0∞) + 1)⁻¹ • pointMasses (A.frozen τ n).charpoly.roots, by
    rw [isProbabilityMeasure_iff, Measure.smul_apply, pointMasses_univ, roots_card_matrix,
      Fintype.card_fin, Nat.cast_add, Nat.cast_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp) (by finiteness)⟩

theorem frozenIntegral (n : ℕ) (f : ℂ → ℂ) :
    (∫ z, f z ∂(A.frozenMeasure τ n : Measure ℂ)) =
      ((A.frozen τ n).charpoly.roots.map f).sum / ((n : ℂ) + 1) := by
  change (∫ z, f z ∂(((n : ℝ≥0∞) + 1)⁻¹ • pointMasses (A.frozen τ n).charpoly.roots)) = _
  rw [integral_smul_measure, integral_pointMasses, ENNReal.toReal_inv,
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp [Complex.real_smul, div_eq_mul_inv, mul_comm]

theorem frozen_support {R : ℝ} (h : A.rowBound τ ≤ R) (n : ℕ) :
    (A.frozenMeasure τ n : Measure ℂ) (closedBall 0 R)ᶜ = 0 := by
  have hzero (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ R) :
      pointMasses s (closedBall 0 R)ᶜ = 0 := by
    induction s using Multiset.induction_on with
    | empty => simp [pointMasses]
    | cons z s ih =>
      have hz : z ∈ closedBall (0 : ℂ) R := by
        rw [mem_closedBall,dist_zero_right]
        exact hs z (Multiset.mem_cons_self _ _)
      have htail := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      simp [pointMasses_cons,htail,Measure.dirac_apply,Set.indicator,hz]
  change (((n : ℝ≥0∞) + 1)⁻¹ • pointMasses (A.frozen τ n).charpoly.roots)
    (closedBall 0 R)ᶜ = 0
  rw [Measure.smul_apply, hzero _ (fun _ ht =>
    (A.frozen_root_le τ n (isRoot_of_mem_roots ht)).trans h), smul_zero]

theorem frozen_subsequence :
    ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure ℂ), StrictMono φ ∧
      Tendsto (A.frozenMeasure τ ∘ φ) atTop (𝓝 ν) := by
  have hc := Selection.compact_probabilities_on (isCompact_closedBall (0 : ℂ) (A.rowBound τ))
  obtain ⟨ν,_,φ,hφ,hν⟩ := hc.tendsto_subseq (x := A.frozenMeasure τ)
    (fun n => A.frozen_support τ le_rfl n)
  exact ⟨φ,ν,hφ,hν⟩

theorem frozen_limit_moment {ν : ProbabilityMeasure ℂ} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hν : Tendsto (A.frozenMeasure τ ∘ φ) atTop (𝓝 ν))
    (m : ℕ) : (∫ z, z^m ∂(ν : Measure ℂ)) = (A.symbol τ ^ m).coeff 0 := by
  have hp : 0 ≤ A.rowBound τ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR : 0 < A.rowBound τ + 1 := add_pos_of_nonneg_of_pos hp one_pos
  have h := weak_moment hR (Eventually.of_forall fun i =>
    A.frozen_support τ (le_add_of_nonneg_right zero_le_one) (φ i)) hν m
  simp only [frozenIntegral] at h
  exact tendsto_nhds_unique h ((A.frozen_moment_limit τ m).comp hφ)

theorem rowBound_uniform :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, A.rowBound x ≤ R := by
  have hc : Continuous (fun x : ℝ => A.rowBound x) :=
    continuous_finsetSum _ (fun d _ => (A.continuous_symbolEntry d).norm)
  obtain ⟨r,hr⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max r 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun x hx => ?_⟩
  exact ((le_abs_self _).trans (hr x hx)).trans (le_max_left _ _)

end HeunSpectralTrees.Operator
