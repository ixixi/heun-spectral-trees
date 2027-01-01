module

public import HeunSpectralTrees.Finite.HighModes

@[expose] public section

/-! # Pairing opposite frequencies for both transport projections -/

namespace HeunSpectralTrees.Finite.High.Modes

open Real Filter Spatial

noncomputable section

theorem first_sum {v : ℤ → ℂ} {V : ℝ} (hs : ∀ n, ‖v (-n)‖ = ‖v n‖)
    (hv : HasSum (variation v) V) : HasSum (dual v 1) V := by
  have hsum : HasSum (fun n : ℤ => 2*variation v (1-n)) (2*V) :=
    ((Equiv.subLeft (1:ℤ)).hasSum_iff.mpr hv).mul_left _
  have hm : Summable (dual v 1) := by
    refine Summable.of_nonneg_of_le (dual_nonneg v 1) (fun n => ?_) hsum.summable
    rw [← first_pair v hs n]
    exact le_add_of_nonneg_right (dual_nonneg v 1 _)
  have hr : HasSum (fun n => dual v 1 (2-n)) (∑' n, dual v 1 n) :=
    (Equiv.subLeft (2:ℤ)).hasSum_iff.mpr hm.hasSum
  have he : (∑' n, dual v 1 n)+(∑' n, dual v 1 n) = 2*V := by
    refine (hm.hasSum.add hr).unique ?_
    simp only [first_pair v hs]
    exact hsum
  rw [← show (∑' n, dual v 1 n) = V by linarith]
  exact hm.hasSum

theorem opposite (n : ℤ) (h : n ≠ 1) (h' : n ≠ -1) :
    weight n+weight (-n) = 2*(n:ℝ)^2/((n:ℝ)^2-1) := by
  have hn : (n:ℝ) ≠ 1 := by exact_mod_cast h
  have hm : (n:ℝ) ≠ -1 := by exact_mod_cast h'
  have hp : (n:ℝ)+1 ≠ 0 := by intro h0; apply hm; linarith
  have := sub_ne_zero.mpr hn
  unfold weight
  push_cast
  rw [show -(n:ℝ)-1 = -((n:ℝ)+1) by ring,neg_div_neg_eq,
    show (n:ℝ)^2-1 = ((n:ℝ)-1)*((n:ℝ)+1) by ring]
  field_simp
  ring

theorem opposite_bound (n : ℤ) (h0 : n ≠ 0) (h : n ≠ 1) (h' : n ≠ -1) :
    weight n+weight (-n) ≤ 8/3 := by
  have hl : 4 ≤ (n:ℝ)^2 := by
    rcases (show n ≤ -2 ∨ 2 ≤ n by omega) with he|he
    · have he' : (n:ℝ) ≤ -2 := by exact_mod_cast he
      nlinarith
    · have he' : 2 ≤ (n:ℝ) := by exact_mod_cast he
      nlinarith
  rw [opposite n h h',div_le_iff₀ (by linarith : 0 < (n:ℝ)^2-1)]
  linarith

def allotment (v : ℤ → ℂ) (n : ℤ) :=
  8/3 * variation v n - 13/6 *
    ((if n = 1 then ‖v 1‖^2 else 0)+(if n = -1 then ‖v 1‖^2 else 0))

theorem zero_pair (v : ℤ → ℂ) (hs : ∀ n, ‖v (-n)‖ = ‖v n‖) (n : ℤ) :
    dual v 0 n + dual v 0 (-n) ≤ allotment v n := by
  rw [dual,dual,zero_sub,zero_sub,neg_neg,hs,← add_mul]
  by_cases h0 : n = 0
  · subst n
    norm_num [weight,allotment,variation]
  by_cases h : n = 1
  · subst n
    norm_num [weight,allotment,variation]
    linarith
  by_cases h' : n = -1
  · subst n
    norm_num [weight,allotment,variation,hs]
    linarith
  simpa [allotment,variation,h,h',h0] using
    mul_le_mul_of_nonneg_right (opposite_bound n h0 h h') (sq_nonneg ‖v n‖)

end
end HeunSpectralTrees.Finite.High.Modes
