module

public import HeunSpectralTrees.Finite.Turns
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

/-! # Invariance of the total turn under a clockwise deformation -/

namespace HeunSpectralTrees.Finite

open scoped ComplexConjugate Real
open Set

variable {k : ℕ}

theorem regular_sum {V : Fin (k+1) → ℂ}
    (h : ∀ i, turns V i = 2*π/((k:ℝ)+1)) : ∑ i, turns V i = 2*π := by
  simp_rw [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  rw [mul_div_cancel₀ _ (by positivity : (k:ℝ)+1 ≠ 0)]

theorem total_turn {V : ℝ → Fin (k+1) → ℂ}
    (hc : ∀ i, ContinuousOn (fun t => V t i) (Icc 0 1))
    (ho : ∀ t ∈ Icc 0 1, Clockwise (V t)) :
    ∑ i, turns (V 1) i = ∑ i, turns (V 0) i := by
  let f (t : ℝ) := ∑ i, turns (V t) i
  have hf : ContinuousOn f (Icc 0 1) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine ContinuousOn.neg <| Complex.continuousOn_arg.comp
      ((hc (i+1)).div (hc i) (fun t ht => (ho t ht).nz i)) ?_
    exact fun t ht => Or.inr ((ho t ht).ratio i).ne
  have hn : (f '' Icc 0 1).Countable := by
    refine (countable_range (fun n : ℤ => n • (2*π))).mono ?_
    rintro _ ⟨t,ht,rfl⟩
    exact (ho t ht).integral
  exact hn.isTotallyDisconnected _ (Subset.refl _) (isPreconnected_Icc.image f hf)
    (mem_image_of_mem f (right_mem_Icc.mpr zero_le_one))
    (mem_image_of_mem f (left_mem_Icc.mpr zero_le_one))

theorem turns_scale {V : Fin (k+1) → ℂ} {a : ℂ} (ha : a ≠ 0)
    {d : Fin (k+1) → ℝ} (hd : ∀ i, 0 < d i) (i : Fin (k+1)) :
    turns (fun j => a*((d j:ℂ)*V j)) i = turns V i := by
  rw [turns,turns,mul_div_mul_left _ _ ha,mul_div_mul_comm,← Complex.ofReal_div,
    Complex.arg_real_mul _ (div_pos (hd _) (hd _))]

theorem seam_turns {S I : Fin (k+1) → ℂ} {a : ℂ} (ha : a ≠ 0)
    (h : ∀ i, S (i+1)-S i = a*I i) (i : Fin (k+1)) :
    turns (fun j => S (j+1)-S j) i = turns I i := by
  rw [turns,turns,h,h,mul_div_mul_left _ _ ha]

end HeunSpectralTrees.Finite
