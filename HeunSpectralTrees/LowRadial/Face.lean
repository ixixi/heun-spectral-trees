module
public import HeunSpectralTrees.LowRadial.Gap
import Mathlib.Tactic.Linarith

/-! # The moving strip and its two lower-dimensional boundary faces -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowRadial
open Complex Real Set

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i j : Fin (k+1)}

theorem origin_strip (hi : i ∈ free Q) (hj : j ∈ free Q) :
    (0:ℂ) ∈ strip (lower Q i j) (upper Q i j) := by
  obtain ⟨hi₁,hi₂⟩ := free_iff.mp hi
  obtain ⟨hj₁,hj₂⟩ := free_iff.mp hj
  exact ⟨max_lt (neg_neg_of_pos hi₁) (sub_neg.mpr hj₂),lt_min (sub_pos.mpr hi₂) hj₁⟩

theorem slide_bounds (hQ : Good Q) (h : i < j) {ζ : ℂ}
    (hζ : ζ.im ∈ Icc (lower Q i j) (upper Q i j)) :
    ∀ r, gap (slide Q i j ζ) r ∈ Icc 0 π := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hζ.1
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp hζ.2
  intro r
  rw [gap_slide Q h]
  split_ifs with he he
  · subst r; exact ⟨by linarith,by linarith⟩
  · subst r; exact ⟨by linarith,by linarith⟩
  · rw [add_zero]; exact hQ.bounds r

theorem fixed_gaps (h : i < j) (hi : i ∈ free Q) (hj : j ∈ free Q) (ζ : ℂ) :
    free (slide Q i j ζ) ⊆ free Q := by
  intro r hr
  rw [free_iff,gap_slide Q h] at hr
  split_ifs at hr with he he
  · exact he.symm ▸ hi
  · exact he.symm ▸ hj
  · rw [add_zero] at hr; exact free_iff.mpr hr

theorem open_gaps (h : i < j) {ζ : ℂ} (hζ : ζ ∈ strip (lower Q i j) (upper Q i j)) :
    i ∈ free (slide Q i j ζ) ∧ j ∈ free (slide Q i j ζ) := by
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hζ.1
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hζ.2
  rw [free_iff,free_iff,gap_slide Q h,gap_slide Q h,ite_eq_left rfl,ite_eq_right h.ne',ite_eq_left rfl]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem fewer_free (h : i < j) (hi : i ∈ free Q) (hj : j ∈ free Q) {ζ : ℂ}
    (hζ : edge (lower Q i j) (upper Q i j) ζ) :
    (free (slide Q i j ζ)).card < (free Q).card := by
  refine Finset.card_lt_card ⟨fixed_gaps h hi hj ζ,?_⟩
  intro he
  obtain ⟨h₁,h₂⟩ := free_iff.mp (he hi)
  obtain ⟨h₃,h₄⟩ := free_iff.mp (he hj)
  rw [gap_slide Q h,ite_eq_left rfl] at h₁ h₂
  rw [gap_slide Q h,ite_eq_right h.ne',ite_eq_left rfl] at h₃ h₄
  rcases hζ with e|e
  · have h' : lower Q i j < ζ.im := max_lt (by linarith) (by linarith)
    exact h'.ne e.symm
  · have h' : ζ.im < upper Q i j := lt_min (by linarith) (by linarith)
    exact h'.ne e

end HeunSpectralTrees.LowRadial
