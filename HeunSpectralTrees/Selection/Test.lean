module

public import HeunSpectralTrees.Selection.EigenLimit
public import HeunSpectralTrees.Selection.Outside

/-!
# The auxiliary equation in the normalization of the local spectral test
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {μ : ProbabilityMeasure ℂ} {w : ℂ}

theorem auxiliary_equation_iff (hq : Q ≠ 0) :
    (∀ᵐ z ∂volume, Q.eval z * cauchy μ z ^ k = z-w) ↔
      ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-w)/Q.eval z := by
  apply eventually_congr
  filter_upwards [ae_eval_ne_zero volume hq] with z hz
  rw [eq_div_iff hz, mul_comm]

/-- Cancel the moving factor at a leading root even when that root is multiple. -/
theorem auxiliary_at_root_iff (hw : Q.IsRoot w) :
    (∀ᵐ z ∂volume, Q.eval z * cauchy μ z ^ k = z-w) ↔
      ∀ᵐ z ∂volume, (Q /ₘ (X - C w)).eval z * cauchy μ z ^ k = 1 := by
  apply eventually_congr
  filter_upwards [(volume : Measure ℂ).ae_ne w] with z hz
  have h := congrArg (eval z) (mul_divByMonic_eq_iff_isRoot.mpr hw)
  rw [eval_mul, eval_sub, eval_X, eval_C] at h
  rw [← h, mul_assoc]
  exact ⟨fun h' ↦ mul_left_cancel₀ (sub_ne_zero.mpr hz) (h'.trans (mul_one _).symm),
    fun h' ↦ by rw [h', mul_one]⟩

theorem spectral_test {A : ℕ → Operator k} {B : Operator k} {N : ℕ → ℕ} {t : ℕ → ℂ}
    (hk : 1 < k) (hN : Tendsto N atTop atTop)
    (ha : ∀ j ∈ Finset.Icc 1 k, ∀ l ≤ j+1,
      Tendsto (fun i ↦ ((A i).Q j).coeff l) atTop (𝓝 ((B.Q j).coeff l)))
    (hs : ∀ᶠ i in atTop, ((A i).matrix (N i)).charpoly.IsRoot (t i))
    (ht : Tendsto t atTop (𝓝 w)) (hw : (B.Q k).eval w ≠ 0) :
    ∃ σ : ProbabilityMeasure ℂ, IsCompact (σ : Measure ℂ).support ∧
      w ∈ (σ : Measure ℂ).support ∧
      (σ : Measure ℂ).support ⊆ convexHull ℝ ((B.Q k).rootSet ℂ) ∧
      ∀ᵐ z ∂volume, cauchy σ z ^ k = (z-w)/(B.Q k).eval z := by
  obtain ⟨σ,hK,haux⟩ := auxiliary_of_spectral_sequence hN ha hs ht
  have hc := ((B.Q k).rootSet_finite ℂ).isCompact_convexHull ℝ
  exact ⟨σ,hc.of_isClosed_subset Measure.isClosed_support hK,
    moving_zero_mem_support hk hw haux,hK,(auxiliary_equation_iff B.monic.ne_zero).mp haux⟩

end HeunSpectralTrees.Selection
