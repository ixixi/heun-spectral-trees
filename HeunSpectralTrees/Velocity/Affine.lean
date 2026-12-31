module
public import HeunSpectralTrees.Velocity.Cuts
import Mathlib.Tactic.Linarith

/-! Piecewise affine velocity in one turn, including the values at the seams. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Velocity

variable {n : ℕ} (w d : Fin (n+1) → ℝ)

/-- Each term contributes its slope times the length already traversed. -/
def affine (z : ℝ) := ∑ j, d j * max 0 (min (w j) (z-cut w j))

theorem affine_cont : Continuous (affine w d) := by unfold affine; fun_prop

variable {w} (hw : ∀ i, 0 < w i)
include hw

theorem affine_at {i : Fin (n+1)} {z : ℝ} (hz : z ∈ Set.Icc (cut w i) (cut w i+w i)) :
    affine w d z = cut (fun j => d j*w j) i + d i*(z-cut w i) := by
  unfold affine
  rw [← Finset.sum_filter_add_sum_filter_not _ (· < i)]
  congr 1
  · have e : Finset.univ.filter (· < i) = Finset.Iio i := by ext a; simp
    rw [e]
    apply Finset.sum_congr rfl
    intro j hj
    have h := (cut_le_cut hw (Finset.mem_Iio.mp hj)).trans hz.1
    rw [min_eq_left (by linarith),max_eq_right (hw j).le]
  · rw [Finset.sum_eq_single_of_mem i (by simp)]
    · rw [min_eq_right (by linarith [hz.2]),max_eq_right (sub_nonneg.mpr hz.1)]
    · intro j hj hji
      have h := lt_of_le_of_ne (le_of_not_gt (Finset.mem_filter.mp hj).2) (Ne.symm hji)
      have he := hz.2.trans (cut_le_cut hw h)
      rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr he)),mul_zero]

theorem affine_zero : affine w d 0 = 0 := by
  have he : (0:ℝ) ∈ Set.Icc (cut w 0) (cut w 0+w 0) := by simp [cut_zero,(hw 0).le]
  rw [affine_at d hw he,cut_zero,cut_zero]
  simp

theorem affine_sum : affine w d (∑ j, w j) = ∑ j, d j*w j := by
  have he : (∑ j, w j) ∈ Set.Icc (cut w (Fin.last n)) (cut w (Fin.last n)+w (Fin.last n)) := by
    rw [← cut_last w]
    exact ⟨le_add_of_nonneg_right (hw _).le,le_rfl⟩
  rw [affine_at d hw he,← cut_last w,add_sub_cancel_left]
  exact cut_last (fun i => d i*w i)

end HeunSpectralTrees.Velocity
