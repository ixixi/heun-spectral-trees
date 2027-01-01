module

public import HeunSpectralTrees.LowRadial.Ordered
public import HeunSpectralTrees.LowRadial.PowerKernel

@[expose] public section

/-! # Enclosing each off-axis singularity by a real power kernel -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology MeasureTheory
noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i j : Fin (k+1)}

def centre (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) :=
  min 1 ‖exp (Q j-Q i)‖

theorem centre_range (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) : centre Q i j ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (norm_nonneg _),min_le_left _ _⟩

theorem centre_cont (i j : Fin (k+1)) : Continuous (fun Q => centre Q i j) := by
  unfold centre
  fun_prop

theorem tip_distance (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |t - centre Q i j| ≤ ‖exp (Q j-Q i)‖ * ‖side Q i j t‖ := by
  have he : exp (Q j-Q i) * side Q i j t = exp (Q j-Q i) - (t:ℂ) := by
    rw [side,mul_sub,mul_one,mul_left_comm _ (t:ℂ),← exp_add,sub_add_sub_cancel,
      sub_self,exp_zero,mul_one]
  rw [← norm_mul,he]
  have h := abs_norm_sub_norm_le (exp (Q j-Q i)) (t:ℂ)
  rw [norm_real,Real.norm_of_nonneg ht.1,abs_sub_comm] at h
  apply le_trans _ h
  unfold centre
  rcases le_total 1 ‖exp (Q j-Q i)‖ with h1|h1
  · rw [min_eq_left h1,abs_of_nonpos (sub_nonpos.mpr ht.2),
      abs_of_nonpos (sub_nonpos.mpr (ht.2.trans h1))]
    linarith
  · rw [min_eq_right h1]

theorem side_ne {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (he : t ≠ centre Q i j) :
    side Q i j t ≠ 0 := by
  intro e
  have h := tip_distance Q i j ht
  rw [e,norm_zero,mul_zero] at h
  exact he (sub_eq_zero.mp (abs_nonpos_iff.mp h))

def envelope (i j : Fin (k+1)) (Q : Fin (k+1) → ℂ) (t : ℝ) :=
  if j = i then ‖density k t‖ else
    ‖exp (Q j-Q i)‖ ^ ((k:ℝ)⁻¹) * powerKernel (-((k:ℝ)⁻¹)) (centre Q i j) t

theorem envelope_nonneg (i j : Fin (k+1)) (Q : Fin (k+1) → ℂ) (t : ℝ) :
    0 ≤ envelope i j Q t := by
  unfold envelope powerKernel
  split_ifs <;> positivity

theorem term_le {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (he : t ≠ centre Q i j) :
    ‖term i Q t j‖ ≤ envelope i j Q t := by
  rw [term,envelope]
  split_ifs
  · exact le_rfl
  rw [sheet_norm,powerKernel]
  have hp : 0 < ‖exp (Q j-Q i)‖ := norm_pos_iff.mpr (exp_ne_zero _)
  have h := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr he))
    (tip_distance Q i j ht) (show -((k:ℝ)⁻¹) ≤ 0 by exact neg_nonpos.mpr (by positivity))
  rw [Real.mul_rpow hp.le (norm_nonneg _),Real.rpow_neg hp.le,inv_mul_le_iff₀
    (Real.rpow_pos_of_pos hp _)] at h
  exact h

theorem ae_centres (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) 1)), t ∈ Ioo (0:ℝ) 1 ∧ ∀ j, t ≠ centre Q i j := by
  refine (ae_restrict_mem measurableSet_Ioo).and (ae_all_iff.mpr fun j => ?_)
  exact ae_restrict_of_ae (ae_iff.mpr (by simp))

end
end HeunSpectralTrees.LowRadial
