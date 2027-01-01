module

public import HeunSpectralTrees.LowContact.BankAverage

@[expose] public section

/-! # Strict width on every ordered ray, allowing any number of ties -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i : Fin (k+1)}

theorem on_another_ray (hQ : Good Q) (i : Fin (k+1)) :
    ∃ j, j ≠ i ∧ |LowRadial.tilt Q i j| < π/2 := by
  by_contra! bad
  have any (j : Fin (k+1)) :
      (Q j).im = (Q i).im ∨ (Q j).im = (Q i).im+2*π ∨ (Q j).im = (Q i).im-2*π := by
    by_cases he : j = i
    · exact Or.inl (by rw [he])
    have hb := (tilt_bound hQ i j).antisymm (bad _ he)
    rw [eq_comm,← sub_eq_zero] at hb
    rcases le_total 0 (LowRadial.tilt Q i j) with e|e
    · rw [abs_of_nonneg e,LowRadial.tilt] at hb
      split_ifs at hb <;> first | left;linarith | right;right;linarith
    rw [abs_of_nonpos e,LowRadial.tilt] at hb
    split_ifs at hb <;> first | left;linarith | right;left;linarith
  have zero (j : Fin (k+1)) : LowRadial.gap Q j = 0 := by
    obtain ⟨hl,hu⟩ := hQ.bounds j
    unfold LowRadial.gap at *
    rcases any j with a|a|a <;> rcases any (j+1) with b|b|b <;> split_ifs at * <;> linarith
  have hh := gap_sum Q
  simp only [zero,Finset.sum_const_zero] at hh
  linarith [pi_pos]

theorem ordered_width (hQ : Good Q) (i : Fin (k+1)) :
    ∃ l u : ℝ, l ≤ 0 ∧ 0 ≤ u ∧ u-l < k ∧ ∀ t ∈ core, totalAngle Q i t ∈ Icc l u := by
  let w := fun j => -2*LowRadial.tilt Q i j/π
  let s := Finset.univ.erase i
  refine ⟨∑ j ∈ s, min 0 (w j), ∑ j ∈ s, max 0 (w j),
    Finset.sum_nonpos (fun j _ => min_le_left _ _),
    Finset.sum_nonneg (fun j _ => le_max_left _ _),?_,?_⟩
  · rw [← Finset.sum_sub_distrib]
    have eq : (∑ _j ∈ s, (1:ℝ)) = k := by simp [s]
    rw [← eq]
    have e (j : Fin (k+1)) : max 0 (w j) - min 0 (w j) = 2*|LowRadial.tilt Q i j|/π := by
      rw [max_sub_min_eq_abs,sub_zero]
      unfold w
      rw [abs_div,abs_mul,abs_of_pos pi_pos,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    obtain ⟨j,hj,he⟩ := on_another_ray hQ i
    apply Finset.sum_lt_sum
    · intro l _
      rw [e,div_le_iff₀ pi_pos]
      linarith [tilt_bound hQ i l]
    exact ⟨j,by simp [s,hj],by rw [e,div_lt_iff₀ pi_pos];linarith⟩
  intro t ht
  have hb (j : Fin (k+1)) : bankAngle Q i j t ∈ Icc (min 0 (w j)) (max 0 (w j)) := by
    rcases le_total (LowRadial.tilt Q i j) 0 with h|h
    · obtain ⟨h₁,h₂⟩ := bankAngle_pos hQ ht.1 h
      exact ⟨(min_le_left _ _).trans h₁,h₂.trans (le_max_right _ _)⟩
    obtain ⟨h₁,h₂⟩ := bankAngle_neg hQ ht.1 h
    exact ⟨(min_le_right _ _).trans h₁,h₂.trans (le_max_left _ _)⟩
  rw [totalAngle,← Finset.sum_erase_add _ _ (Finset.mem_univ i),bank_self hQ i ht,add_zero]
  exact ⟨Finset.sum_le_sum fun j _ => (hb j).1,Finset.sum_le_sum fun j _ => (hb j).2⟩

end Broken
end HeunSpectralTrees.LowContact.Motion
