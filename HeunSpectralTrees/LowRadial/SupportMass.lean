module

public import HeunSpectralTrees.LowRadial.KernelLimit
public import HeunSpectralTrees.LowRadial.Disk

@[expose] public section

/-! # Strict positivity of the limiting normal component -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
noncomputable section

variable {γ : ℝ → ℂ} {p c q : ℂ} {C : ℝ}

theorem limit_positive (h : ‖q-c‖ ≤ ‖p-c‖) (he : q ≠ p) :
    0 < pairKernel (p-c) (p-q) 0 := by
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he.symm))
  have hh : 0 < ⟪p-c,p-q⟫ := by linarith [support_ineq h]
  simpa [pairKernel,kernel_formula] using add_pos (div_pos hh hp) (div_pos hh hp)

theorem measure_away (hc : ContinuousOn γ (Icc 0 1)) (he : γ 0 ≠ p) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ s ∈ Ioo (0:ℝ) b, γ s ≠ p := by
  have h₀ : (0:ℝ) ∈ Icc 0 1 := by simp
  have h := (hc 0 h₀).eventually_ne he
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨δ,hδ,h'⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨min δ 1,lt_min hδ zero_lt_one,min_le_right _ _,fun s hs => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs.2
  refine h' ?_ ⟨hs.1.le,h₂.le⟩
  simpa [Real.dist_eq,abs_of_pos hs.1] using h₁

theorem support_positive (hc : ContinuousOn γ (Icc 0 1)) (he : γ 0 ≠ p)
    (hm : ∀ s ∈ Icc (0:ℝ) 1, ‖γ s-c‖ ≤ ‖p-c‖)
    (hC : 0 ≤ C) (h : ∀ s ∈ Icc (0:ℝ) 1, |⟪p-c,p-γ s⟫| ≤ C*‖p-γ s‖^2) :
    0 < ∫ s in Ioo (0:ℝ) 1, pairKernel (p-c) (p-γ s) 0 := by
  let f (s : ℝ) := pairKernel (p-c) (p-γ s) 0
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  have hg : AEStronglyMeasurable γ μ := (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hme : AEStronglyMeasurable f μ := by
    apply AEMeasurable.aestronglyMeasurable
    have hγ : AEMeasurable γ μ := hg.aemeasurable
    unfold f pairKernel normalKernel
    fun_prop
  have hi : Integrable f μ := by
    refine (show Integrable (fun _ => 8*C) μ from
      integrableOn_const measure_Ioo_lt_top.ne).mono' hme ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
    rw [Real.norm_eq_abs]
    exact bound_normal hC (h s (Ioo_subset_Icc_self hs)) (by simp)
  have hn : 0 ≤ᵐ[μ] f := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
    by_cases he' : γ s = p
    · simp [f,he',pairKernel,normalKernel]
    exact (limit_positive (hm s (Ioo_subset_Icc_self hs)) he').le
  rw [integral_pos_iff_support_of_nonneg_ae hn hi]
  obtain ⟨b,hb,hb',haway⟩ := measure_away hc he
  have ht : Ioo (0:ℝ) b ⊆ Function.support f := by
    intro s hs
    exact (limit_positive (hm s ⟨hs.1.le,hs.2.le.trans hb'⟩) (haway s hs)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono ht)
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo_right hb')]
  exact isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hb)

end
end HeunSpectralTrees.LowRadial
