module

public import HeunSpectralTrees.LowRadial.Majorant
public import HeunSpectralTrees.LowRadial.VariableBound

@[expose] public section

/-! # Continuity up to all ordered coincidences of directions -/

namespace HeunSpectralTrees.LowRadial
open Complex MeasureTheory Set Filter Topology
noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i j : Fin (k+1)}

theorem envelope_integral_cont (hk : 1 < k) (i j : Fin (k+1)) :
    Continuous (fun Q => ∫ t in Ioo (0:ℝ) 1, envelope i j Q t) := by
  by_cases h : j = i
  · simp only [envelope,ite_eq_left h]
    exact continuous_const
  simp only [envelope,ite_eq_right h,integral_const_mul]
  apply Continuous.mul
  · exact (by fun_prop : Continuous fun Q : Fin (k+1) → ℂ => ‖exp (Q j-Q i)‖).rpow_const
      (fun Q => Or.inl (norm_ne_zero_iff.mpr (exp_ne_zero _)))
  · exact (kernel_continuous (show -1 < -((k:ℝ)⁻¹) from
      neg_lt_neg (inv_lt_one_of_one_lt₀ (by exact_mod_cast hk)))).comp_continuous
        (centre_cont i j) (fun P => centre_range P i j)

theorem dominant_integral_cont (hk : 1 < k) (i : Fin (k+1)) (C : ℝ) :
    Continuous (fun Q => ∫ t in Ioo (0:ℝ) 1, dominant i C Q t) := by
  have hh (Q : Fin (k+1) → ℂ) : (∫ t in Ioo (0:ℝ) 1, dominant i C Q t) =
      C * ∑ j, ∫ t in Ioo (0:ℝ) 1, envelope i j Q t := by
    unfold dominant
    rw [integral_const_mul,integral_finsetSum]
    intro j _
    exact envelope_integrable hk i j Q
  simp_rw [hh]
  exact continuous_const.mul (continuous_finsetSum _ fun j _ => envelope_integral_cont hk i j)

theorem envelope_contAt {t : ℝ} (h : t ≠ centre Q i j) :
    ContinuousAt (fun P => envelope i j P t) Q := by
  unfold envelope
  split_ifs
  · exact continuousAt_const
  unfold powerKernel
  apply ContinuousAt.mul
  · exact (by fun_prop : ContinuousAt (fun P : Fin (k+1) → ℂ => ‖exp (P j-P i)‖) Q).rpow_const
      (Or.inl (norm_ne_zero_iff.mpr (exp_ne_zero _)))
  · exact (continuousAt_const.sub (centre_cont i j).continuousAt).abs.rpow_const
      (Or.inl (abs_ne_zero.mpr (sub_ne_zero.mpr h)))

theorem dominant_ae (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (C : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), ContinuousAt (fun P => dominant i C P t) Q := by
  filter_upwards [ae_centres Q i] with t ht
  exact continuousAt_const.mul (tendsto_finsetSum _ fun j _ => envelope_contAt (ht.2 j))

theorem fibre_fixed {X : Type} [TopologicalSpace X] {f : X → ℝ → ℂ} {t : ℝ} {x : X}
    (h : ContinuousAt (fun p : X × ℝ => f p.1 p.2) (x,t)) : ContinuousAt (fun q => f q t) x :=
  h.comp_of_eq (f := fun q => (q,t)) (by fun_prop) rfl

theorem term_fibre_cont (hQ : Good Q) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (he : t ≠ centre Q i j) : ContinuousAt (fun P => term i P t j) Q := by
  apply fibre_fixed (f := fun P y => term i P y j)
  refine term_cont hQ (Ioo_subset_Icc_self ht) ⟨fun _ => ht,fun _ => ?_⟩
  exact side_ne (Ioo_subset_Icc_self ht) he

theorem kernel_at (hQ : Good Q) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (he : ∀ j, t ≠ centre Q i j) : ContinuousAt (fun P => kernel i P t) Q := by
  unfold kernel
  exact product_continuousAt (g := fun P j => term i P t j) Finset.univ
    (fun j _ => term_fibre_cont hQ ht (he j))

theorem kernel_ae (hQ : Good Q) (i : Fin (k+1)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), ContinuousAt (fun P => kernel i P t) Q :=
  (ae_centres Q i).mono (fun _ ht => kernel_at hQ ht.1 ht.2)

theorem kernel_integral_cont (hk : 1 < k) (i : Fin (k+1)) :
    ContinuousOn (fun Q => ∫ t in Ioo (0:ℝ) 1, kernel i Q t) {P | Good P} := by
  intro Q hQ
  obtain ⟨C,hC⟩ := kernel_bound hQ i
  refine variable_bound (kernel_integrableOn hk i hQ) ?_ (dominant_integrable hk i C Q)
    (.of_forall (dominant_integrable hk i C)) hC.self_of_nhds
    (hC.filter_mono nhdsWithin_le_nhds) ?_ ?_
    (dominant_integral_cont hk i C).continuousWithinAt
  · exact eventually_mem_nhdsWithin.mono fun P hp => kernel_integrableOn hk i hp
  · exact (kernel_ae hQ i).mono fun _ ht => ht.continuousWithinAt
  · exact (dominant_ae Q i C).mono fun _ ht => ht.continuousWithinAt

theorem periods_continuous (hk : 1 < k) : ContinuousPeriods (k := k) periods := by
  intro i
  have hp : Continuous (fun Q : Fin (k+1) → ℂ => radialFactor Q i) := by
    unfold radialFactor
    fun_prop
  exact hp.continuousOn.mul (kernel_integral_cont hk i)

end
end HeunSpectralTrees.LowRadial
