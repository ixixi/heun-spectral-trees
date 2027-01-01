module

public import HeunSpectralTrees.Finite.LowContour
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! # Combining the two sums of interval lengths -/

namespace HeunSpectralTrees.LowRadial
open HeunSpectralTrees.Finite.Low Finset
noncomputable section

variable {k m : ℕ} {p q : ℕ → ℝ}

def RayIdentity (k m : ℕ) (p q : ℕ → ℝ) :=
  (∑ j ∈ range (m+1), phase k j * p j) =
  ∑ j ∈ range (k+1-m+1), phase k (1-(j:ℤ)) * q j

def joined (k m : ℕ) (p q : ℕ → ℝ) (i : ℕ) :=
  (if i ≤ m then p i else 0) + if k+1-i ≤ k+1-m then q (k+1-i) else 0

def middle (k m : ℕ) (p q : ℕ → ℝ) (j : ℕ) :=
  joined k m p q (j+1)

theorem join_pos (hm : m ≤ k)
    (hp : ∀ i ≤ m, 0 < p i) (hq : ∀ i ≤ k+1-m, 0 < q i) :
    ∀ j < k, 0 < middle k m p q j := by
  intro j hj
  unfold middle joined
  split_ifs with h h'
  · exact add_pos (hp _ h) (hq _ h')
  · exact add_pos_of_pos_of_nonneg (hp _ h) le_rfl
  · exact add_pos_of_nonneg_of_pos le_rfl (hq _ (by omega))
  · omega

theorem join_zero (hm : 1 ≤ m) (hm' : m ≤ k) :
    joined k m p q 0 = p 0 := by
  rw [joined,ite_eq_left (Nat.zero_le _),ite_eq_right (by omega),add_zero]

theorem join_last (hm : m ≤ k) :
    joined k m p q (k+1) = q 0 := by
  rw [joined,ite_eq_right (by omega),Nat.sub_self,ite_eq_left (Nat.zero_le _),zero_add]

theorem truncated_sum {a b : ℕ} (ha : a ≤ b) (f : ℕ → ℂ) (u : ℕ → ℝ) :
    (∑ j ∈ range (b+1), f j * ↑(if j ≤ a then u j else 0)) =
    ∑ j ∈ range (a+1), f j * u j := by
  let g := fun j => f j * ↑(if j ≤ a then u j else (0:ℝ))
  have hs : range (a+1) ⊆ range (b+1) := range_mono (by omega)
  rw [← sum_subset (f := g) hs (by
    intro i hi hi'
    simp only [mem_range] at hi'
    simp [g,ite_eq_right (show ¬ i ≤ a by omega)])]
  refine sum_congr rfl ?_
  intro i hi
  simp only [mem_range] at hi
  unfold g
  rw [ite_eq_left (show i ≤ a by omega)]

theorem total_zero (hk : 0 < k) (hm : m ≤ k) (h : RayIdentity k m p q) :
    (∑ j ∈ range (k+1+1), phase k j * joined k m p q j) = 0 := by
  simp only [joined,Complex.ofReal_add,mul_add,sum_add_distrib]
  rw [truncated_sum (show m ≤ k+1 by omega) (fun i => phase k i) p]
  have hn := truncated_sum (show k+1-m ≤ k+1 by omega) (fun i => phase k (1-(i:ℤ))) q
  unfold RayIdentity at h
  rw [h,← hn]
  apply eq_neg_iff_add_eq_zero.mp
  rw [← sum_range_reflect (fun j => phase k (j:ℤ) *
    ↑(if k+1-j ≤ k+1-m then q (k+1-j) else (0:ℝ))) (k+1+1),← sum_neg_distrib]
  refine sum_congr rfl ?_
  intro j hj
  simp only [mem_range] at hj
  rw [show k+1+1-1 = k+1 by omega,show k+1-(k+1-j) = j by omega,
    show ((k+1-j:ℕ):ℤ) = k+(1-(j:ℤ)) by omega,phase_opposite hk,neg_mul,neg_neg]

theorem contour_of_rays (hm : 1 ≤ m) (hm' : m ≤ k) (h : RayIdentity k m p q) :
    contour k (middle k m p q) (p 0) (q 0) = 0 := by
  have t := total_zero (by omega) hm' h
  rw [sum_range_succ,sum_range_succ',join_zero hm hm',join_last hm',add_comm _ (phase k (↑(0 : ℕ)) * (p 0 : ℂ))] at t
  simpa only [contour,middle,Nat.cast_add,Nat.cast_one,Nat.cast_zero,phase_zero,one_mul] using t

end
end HeunSpectralTrees.LowRadial
