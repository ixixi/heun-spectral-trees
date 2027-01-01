module

public import HeunSpectralTrees.Spatial.Schwarz

@[expose] public section

/-! # The area and the first mode of the angular Fourier expansion -/

namespace HeunSpectralTrees.Finite.High.Modes

open Real Filter Spatial

noncomputable section

def area (c : ℤ → ℂ) (n : ℤ) := (n:ℝ)*‖c n‖^2
def variation (v : ℤ → ℂ) (n : ℤ) := if n = 0 then 0 else ‖v n‖^2

theorem variation_nonneg (v : ℤ → ℂ) (n : ℤ) : 0 ≤ variation v n := by
  unfold variation
  split <;> positivity

theorem area_cost (c : ℤ → ℂ) (n : ℤ) :
    (if n = 1 then ‖c 1‖^2 else 0) ≤ area c n + fourierEnergy c n/2 := by
  by_cases h : n = 1
  · subst n
    simp [area,fourierEnergy,penalty]
  rw [ite_eq_right h]
  have hn := penalty_nonneg (-n)
  unfold penalty at hn
  push_cast at hn
  unfold area fourierEnergy penalty
  linear_combination (‖c n‖^2/2)*hn

theorem mode_sq {c : ℤ → ℂ} {A E : ℝ} (ha : HasSum (area c) A)
    (he : HasSum (fourierEnergy c) E) : ‖c 1‖^2 ≤ A+E/2 :=
  hasSum_le (area_cost c) (hasSum_ite_eq (1:ℤ) (‖c 1‖^2)) (ha.add (he.div_const 2))

def weight (n : ℤ) : ℝ := (n:ℝ)/((n:ℝ)-1)
def dual (v : ℤ → ℂ) (j n : ℤ) := weight n * ‖v (j-n)‖^2

theorem weight_nonneg (n : ℤ) : 0 ≤ weight n := by
  unfold weight
  rcases le_or_gt n 0 with h|h
  · have h' : (n:ℝ) ≤ 0 := by exact_mod_cast h
    rw [← neg_div_neg_eq]
    exact div_nonneg (by linarith) (by linarith)
  · have h' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h
    exact div_nonneg (by linarith) (by linarith)

theorem dual_nonneg (v : ℤ → ℂ) (j n : ℤ) : 0 ≤ dual v j n :=
  mul_nonneg (weight_nonneg n) (sq_nonneg _)

theorem reflection (n : ℤ) (h : n ≠ 1) : weight n+weight (2-n) = 2 := by
  have hn : (n:ℝ) ≠ 1 := by exact_mod_cast h
  unfold weight
  push_cast
  rw [show 2-(n:ℝ)-1 = -((n:ℝ)-1) by ring, div_neg]
  have := sub_ne_zero.mpr hn
  field_simp
  ring

theorem first_pair (v : ℤ → ℂ) (hs : ∀ n, ‖v (-n)‖ = ‖v n‖) (n : ℤ) :
    dual v 1 n + dual v 1 (2-n) = 2*variation v (1-n) := by
  by_cases h : n = 1
  · subst n
    norm_num [dual,weight,variation]
  rw [dual,dual,show 1-(2-n) = -(1-n) by ring,hs,← add_mul,reflection n h,variation,
    ite_eq_right (by omega)]

end
end HeunSpectralTrees.Finite.High.Modes
