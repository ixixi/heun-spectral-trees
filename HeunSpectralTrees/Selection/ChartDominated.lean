module

public import HeunSpectralTrees.Selection.ChartImage
public import HeunSpectralTrees.Selection.KernelBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated passage to the limit against tests on a compact chart
-/

@[expose] public noncomputable section

open Filter Topology MeasureTheory

namespace HeunSpectralTrees.Selection

variable {w : ℂ → ℂ} {K : Set ℂ}

theorem ae_chart_ne_zero (hk : IsCompact K) (hinj : Set.InjOn w K) :
    ∀ᵐ z ∂volume.restrict K, w z ≠ 0 := by
  have ht : (K ∩ {z | w z = 0}).Subsingleton :=
    fun _ h _ h' ↦ hinj h.1 h'.1 (Eq.trans h.2 (Eq.symm h'.2))
  have hh : volume (K ∩ {z | w z = 0}) = 0 := ht.countable.measure_zero _
  rw [ae_iff]
  simp only [not_not]
  rw [Measure.restrict_apply' hk.measurableSet, Set.inter_comm]
  exact hh

theorem compact_test_limit {E : Type*} [NormedField E] [NormedSpace ℝ E]
    {f : ℕ → ℂ → E} {g p : ℂ → E} {b : ℂ → ℝ}
    (hk : IsCompact K) (hp : Continuous p) (hs : Function.support p ⊆ K)
    (hf : ∀ n, ContinuousOn (f n) K) (hi : IntegrableOn b K volume)
    (hb : ∀ n, ∀ᵐ z ∂volume.restrict K, ‖f n z‖ ≤ b z)
    (ht : ∀ᵐ z ∂volume.restrict K, Tendsto (fun n ↦ f n z) atTop (𝓝 (g z))) :
    Tendsto (fun n ↦ ∫ z, f n z * p z) atTop (𝓝 (∫ z, g z * p z)) := by
  have he (q : ℂ → E) : (∫ z in K, q z * p z) = ∫ z, q z * p z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
      mul_eq_zero_of_right _ (not_not.mp (fun h ↦ hz (hs h)))
  simp_rw [← he]
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hp.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun z ↦ b z * C)
    (fun n ↦ ((hf n).mul hp.continuousOn).aestronglyMeasurable hk.measurableSet)
    (Integrable.mul_const hi _) (fun n ↦ ?_) ?_
  · filter_upwards [hb n,ae_restrict_mem hk.measurableSet] with z hz h
    rw [norm_mul]
    exact mul_le_mul hz (hC z h) (norm_nonneg _) ((norm_nonneg _).trans hz)
  · filter_upwards [ht] with z hz
    exact hz.mul_const _

end HeunSpectralTrees.Selection
