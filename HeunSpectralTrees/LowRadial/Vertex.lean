module
public import HeunSpectralTrees.LowRadial.Gap
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! # Zero-dimensional faces are precisely the two-ray configurations -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowRadial
open Real Set

variable {k : ℕ} {Q : Fin (k+1) → ℂ}

def Vertex (Q : Fin (k+1) → ℂ) :=
  ∃ i j : Fin (k+1), i < j ∧ ∀ r, gap Q r = if r = i ∨ r = j then π else 0

def straight (Q : Fin (k+1) → ℂ) := Finset.univ.filter (fun i => gap Q i = π)

theorem gap_count (hQ : Good Q) :
    (∑ i ∈ free Q, gap Q i) + ((straight Q).card:ℝ)*π = 2*π := by
  have h : ∑ i ∈ straight Q, π = ((straight Q).card:ℝ)*π := by
    rw [Finset.sum_const,nsmul_eq_mul]
  rw [← h,free,straight,Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib,← gap_sum Q]
  refine Finset.sum_congr rfl ?_
  intro i _
  obtain ⟨ha,hb⟩ := hQ.bounds i
  split_ifs with h₁ h₂ h₂
  · exact (h₁.2.ne h₂).elim
  · exact add_zero _
  · exact (zero_add _).trans h₂.symm
  · have he : gap Q i = 0 := by
      by_contra hn
      exact h₁ ⟨lt_of_le_of_ne ha (Ne.symm hn),lt_of_le_of_ne hb h₂⟩
    rw [zero_add,he]

theorem vertex_of_empty (hQ : Good Q) (he : free Q = ∅) : Vertex Q := by
  have hs := gap_count hQ
  rw [he,Finset.sum_empty,zero_add] at hs
  have hn : (straight Q).card = 2 := by
    exact_mod_cast mul_right_cancel₀ Real.pi_pos.ne' hs
  obtain ⟨i,j,hij,e⟩ := Finset.card_eq_two.mp hn
  have h (r : Fin (k+1)) : gap Q r = if r = i ∨ r = j then π else 0 := by
    have ht : gap Q r = π ↔ r = i ∨ r = j := by
      have h₀ := Finset.ext_iff.mp e r
      simpa [straight] using h₀
    rw [if_congr ht.symm rfl rfl]
    split_ifs with hh
    · exact hh
    · obtain ⟨ha,hb⟩ := hQ.bounds r
      by_contra h'
      have hm : r ∈ free Q := free_iff.mpr ⟨lt_of_le_of_ne ha (Ne.symm h'),
        lt_of_le_of_ne hb hh⟩
      rw [he] at hm
      exact Finset.notMem_empty _ hm
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact ⟨i,j,h',h⟩
  · exact ⟨j,i,h',fun r => by rw [if_congr or_comm rfl rfl]; exact h r⟩

theorem two_free (hQ : Good Q) (he : ¬ Vertex Q) :
    ∃ i j, i < j ∧ i ∈ free Q ∧ j ∈ free Q := by
  have h : 1 < (free Q).card := by
    have hn : 0 < (free Q).card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (fun e => he (vertex_of_empty hQ e)))
    by_contra! h'
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show (free Q).card = 1 by omega)
    obtain ⟨ha,hb⟩ := free_iff.mp (show i ∈ free Q by rw [hi]; simp)
    have hs := gap_count hQ
    rw [hi,Finset.sum_singleton] at hs
    have h₁ : (1:ℝ) < (straight Q).card := by
      apply (mul_lt_mul_iff_left₀ Real.pi_pos).mp
      linarith
    have h₂ : ((straight Q).card:ℝ) < 2 := by
      apply (mul_lt_mul_iff_left₀ Real.pi_pos).mp
      linarith
    have h₃ : 1 < (straight Q).card := by exact_mod_cast h₁
    have h₄ : (straight Q).card < 2 := by exact_mod_cast h₂
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp h
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact ⟨i,j,h',hi,hj⟩
  · exact ⟨j,i,h',hj,hi⟩

end HeunSpectralTrees.LowRadial
