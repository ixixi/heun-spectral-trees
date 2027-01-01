module

public import HeunSpectralTrees.LowRadial.Centre
public import HeunSpectralTrees.LowRadial.Separate

@[expose] public section

/-! # A common constant on the nonsingular factors near each fixed configuration -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology MeasureTheory
noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i j : Fin (k+1)}

theorem term_except (hQ : Good Q) (i : Fin (k+1)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ r, ∀ j, j ≠ r → ContinuousAt
      (fun p : (Fin (k+1) → ℂ) × ℝ => term i p.1 p.2 j) (Q,t) := by
  by_cases h : ∃ r, r ≠ i ∧ side Q i r t = 0
  · obtain ⟨r,hr,he⟩ := h
    have h0 : t ≠ 0 := by
      intro ht
      simp [side,ht] at he
    have h1 : t ≠ 1 := by
      intro ht
      have hz := side_zero he
      rw [ht,ofReal_one,one_mul] at hz
      exact hr (hQ.distinct hz)
    refine ⟨r,fun j hj => term_cont hQ ht ⟨fun _ => ⟨ht.1.lt_of_ne h0.symm,
      ht.2.lt_of_ne h1⟩,fun _ he' => hj (hQ.distinct ?_)⟩⟩
    exact (side_zero he').trans (side_zero he).symm
  · refine ⟨i,fun j hj => term_cont hQ ht ⟨fun e => (hj e).elim,fun _ e => ?_⟩⟩
    exact h ⟨j,hj,e⟩

def dominant (i : Fin (k+1)) (C : ℝ) (Q : Fin (k+1) → ℂ) (t : ℝ) :=
  C * ∑ j, envelope i j Q t

theorem kernel_bound (hQ : Good Q) (i : Fin (k+1)) :
    ∃ C : ℝ, ∀ᶠ P in 𝓝 Q, ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      ‖kernel i P t‖ ≤ dominant i C P t := by
  obtain ⟨C,hC,h⟩ := single_exception isCompact_Icc (term i) (x := Q)
    (fun _ ht => term_except hQ i ht)
  refine ⟨C,?_⟩
  filter_upwards [h] with P hp
  filter_upwards [ae_centres P i] with t ht
  obtain ⟨j,hj⟩ := hp t (Ioo_subset_Icc_self ht.1)
  rw [kernel,← Finset.prod_erase_mul _ _ (Finset.mem_univ j),norm_mul,dominant]
  exact mul_le_mul hj ((term_le (Ioo_subset_Icc_self ht.1) (ht.2 j)).trans
    (Finset.single_le_sum (f := fun l => envelope i l P t) (fun l _ => envelope_nonneg _ _ _ _)
      (Finset.mem_univ j))) (norm_nonneg _) hC

theorem envelope_integrable (hk : 1 < k) (i j : Fin (k+1)) (Q : Fin (k+1) → ℂ) :
    IntegrableOn (envelope i j Q) (Ioo (0:ℝ) 1) := by
  have ha : -1 < -((k:ℝ)⁻¹) := neg_lt_neg (inv_lt_one_of_one_lt₀ (by exact_mod_cast hk))
  unfold envelope
  split_ifs
  · exact (integrable_density hk).norm
  · exact (kernel_integrable ha (centre_range Q i j)).const_mul _

theorem dominant_integrable (hk : 1 < k) (i : Fin (k+1)) (C : ℝ)
    (Q : Fin (k+1) → ℂ) : IntegrableOn (dominant i C Q) (Ioo (0:ℝ) 1) :=
  (integrable_finsetSum _ (fun j _ => envelope_integrable hk i j Q)).const_mul C

theorem kernel_integrableOn (hk : 1 < k) (i : Fin (k+1)) (hQ : Good Q) :
    IntegrableOn (kernel i Q) (Ioo (0:ℝ) 1) := by
  obtain ⟨C,h⟩ := kernel_bound hQ i
  exact (dominant_integrable hk i C Q).mono' (kernel_measurable _ _).aestronglyMeasurable
    h.self_of_nhds

end
end HeunSpectralTrees.LowRadial
