module

public import HeunSpectralTrees.Spatial.Paired

@[expose] public section

/-! # The two-sided Fourier weight and the dual quadratic form -/

namespace HeunSpectralTrees.Spatial

open Real Set Phase

noncomputable section

def penalty (n : ℤ) := (n:ℝ)*((n:ℝ)-1)

theorem penalty_nonneg (n : ℤ) : 0 ≤ penalty n := by
  unfold penalty
  rcases le_or_gt n 0 with h|h
  · have h' : (n:ℝ) ≤ 0 := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos h' (by linarith)
  · have h' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

theorem penalty_ne {n : ℤ} (hn : ¬(n=0 ∨ n=1)) : penalty n ≠ 0 := by
  have h₀ : (n:ℝ) ≠ 0 := by exact_mod_cast (not_or.mp hn).1
  have h₁ : (n:ℝ) ≠ 1 := by exact_mod_cast (not_or.mp hn).2
  exact mul_ne_zero h₀ (sub_ne_zero.mpr h₁)

theorem two_tails {f : ℤ → ℝ} {z : ℝ} (hn : ∀ i, 0 ≤ f i)
    (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (hs : HasSum (fun n : ℕ => f (-(n+1)) + f (n+2)) z) : HasSum f z := by
  have hL : Summable (fun n : ℕ => f (-(n+1))) :=
    Summable.of_nonneg_of_le (fun n => hn _) (fun n => le_add_of_nonneg_right (hn _)) hs.summable
  have hR : Summable (fun n : ℕ => f (n+2)) :=
    Summable.of_nonneg_of_le (fun n => hn _) (fun n => le_add_of_nonneg_left (hn _)) hs.summable
  have hR' : HasSum (fun n : ℕ => f n) (∑' n : ℕ, f (n+2)) := by
    rw [← hasSum_nat_add_iff' 2]
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_zero,Nat.cast_one,h₀,h₁,
      zero_add,sub_zero,Nat.cast_add,Nat.cast_ofNat] using hR.hasSum
  rw [hs.unique (hL.hasSum.add hR.hasSum),add_comm]
  exact HasSum.of_nat_of_neg_add_one hR' hL.hasSum

def dualTerm (x y a b : ℝ) (n : ℤ) := ‖response x y a b n‖^2/penalty n

theorem dual_nonneg (x y a b : ℝ) (n : ℤ) : 0 ≤ dualTerm x y a b n :=
  div_nonneg (sq_nonneg _) (penalty_nonneg _)

theorem magnitude_sum {x y : ℝ} (a b : ℝ) (hx : 0 < x) (hy : 0 < y) (hs : x+y ≤ 1) :
    HasSum (dualTerm x y a b) (magnitude x y a b) := by
  apply two_tails (dual_nonneg x y a b)
  · simp [dualTerm,penalty]
  · simp [dualTerm,penalty]
  have he (n : ℕ) : dualTerm x y a b (-(n+1)) + dualTerm x y a b (n+2) =
      mode x y a b n := by
    unfold dualTerm penalty mode coeff
    push_cast
    rw [show -((n:ℝ)+1)*(-((n:ℝ)+1)-1) = ((n:ℝ)+1)*((n:ℝ)+2) by ring,
      show ((n:ℝ)+2)*((n:ℝ)+2-1) = ((n:ℝ)+1)*((n:ℝ)+2) by ring]
    ring
  simp only [he]
  exact mode_sum a b hx hy hs

end
end HeunSpectralTrees.Spatial
