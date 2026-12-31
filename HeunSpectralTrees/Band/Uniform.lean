module

public import HeunSpectralTrees.Band.Rate
public import HeunSpectralTrees.Band.Symbol
import Mathlib.Tactic.Linarith

/-! # A uniform error bound over bounded sets of coefficients -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Polynomial

variable {k n j : ℕ} {A : Operator k} {C R : ℝ}

def CoefficientsBounded (A : Operator k) (R : ℝ) : Prop :=
  ∀ r ∈ Finset.Icc 1 k, ∀ l ≤ r+1, ‖(A.Q r).coeff l‖ ≤ R

theorem CoefficientsBounded.one_le (hA : CoefficientsBounded A R) : 1 ≤ R := by
  have h := hA k (Finset.mem_Icc.mpr ⟨A.pos, le_rfl⟩) (k+1) le_rfl
  rwa [A.top_coeff, norm_one] at h

theorem CoefficientsBounded.coeff (hA : CoefficientsBounded A R)
    {r : ℕ} (hr : r ∈ Finset.Icc 1 k) (i : ℤ) :
    ‖coeffZ (A.Q r) i‖ ≤ R := by
  have hp := zero_le_one.trans hA.one_le
  unfold coeffZ
  split
  · by_cases h : i.toNat ≤ r + 1
    · exact hA r hr _ h
    rw [coeff_eq_zero_of_natDegree_lt ((A.degree_le r hr).trans_lt (by omega)), norm_zero]
    exact hp
  · rwa [norm_zero]

theorem CoefficientsBounded.lambda_error (hA : CoefficientsBounded A R) (hn : 0 < n) :
    (n : ℝ) * ‖A.lambda n / (n : ℂ)^k - 1‖ ≤ rate k R := by
  have h := combination_error A.pos le_rfl hn (fun r => (A.Q r).coeff (r+1))
    (fun r hr => hA r hr _ le_rfl)
  rw [A.top_coeff, div_self (Nat.cast_ne_zero.mpr hn.ne'), one_pow, one_mul] at h
  exact h

theorem denominator_lower {q : ℂ} (hn : 0 < n)
    (hq : (n : ℝ) * ‖q - 1‖ ≤ C) (h : 2 * C ≤ n) : 1/2 ≤ ‖q‖ := by
  have hu : ‖q-1‖ ≤ 1/2 :=
    le_of_mul_le_mul_left (hq.trans (by linarith)) (by positivity : 0 < (n : ℝ))
  have hl := norm_sub_norm_le (1 : ℂ) q
  rw [norm_one, norm_sub_rev] at hl
  linarith

theorem ratio_error {p q x : ℂ} (hn : 0 < n)
    (hp : (n : ℝ) * ‖p - x‖ ≤ C) (hq : (n : ℝ) * ‖q - 1‖ ≤ C)
    (hx : ‖x‖ ≤ R) (h : 2 * C ≤ n) :
    (n : ℝ) * ‖p / q - x‖ ≤ 2 * (C + R * C) := by
  have hl := denominator_lower hn hq h
  have hpos : 0 < ‖q‖ := by linarith
  have he : p / q - x = ((p-x) - x * (q-1)) / q := by
    rw [show p - x - x * (q-1) = p - x*q by ring, sub_div,
      mul_div_cancel_right₀ _ (norm_pos_iff.mp hpos)]
  have hmul : (n : ℝ) * ‖x * (q-1)‖ ≤ R * C := by
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul hx hq (by positivity) ((norm_nonneg _).trans hx)
  rw [he, norm_div, ← mul_div_assoc, div_le_iff₀ hpos]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Nat.cast_nonneg n)).trans ?_
  rw [mul_add]
  refine (add_le_add hp hmul).trans ?_
  have hc := (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)).trans hp
  have hr := (norm_nonneg _).trans hx
  exact (show C + R * C = 2 * (C + R * C) * (1/2) by ring).le.trans
    (mul_le_mul_of_nonneg_left hl (by positivity))

theorem CoefficientsBounded.entry_error (hA : CoefficientsBounded A R)
    (hn : 0 < n) (h : 2 * rate k R ≤ n) (hj : j ≤ n) (d : ℤ) :
    (n : ℝ) * ‖A.entry n j d - A.symbolEntry ((j : ℂ) / n) d‖ ≤
      2 * (rate k R + R * rate k R) := by
  let f (r : ℕ) := coeffZ (A.Q r) (d+r)
  have hp := combination_error A.pos hj hn f (fun _ hr => hA.coeff hr _)
  have hx : ‖f k * ((j : ℂ) / n)^k‖ ≤ R := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (site_norm_le hj hn))).trans
        (hA.coeff (Finset.mem_Icc.mpr ⟨A.pos,le_rfl⟩) _)
  have he := ratio_error hn hp (hA.lambda_error hn) hx h
  have hn' : (n : ℂ)^k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')
  rw [div_div_div_cancel_right₀ hn', div_eq_inv_mul] at he
  rw [entry, symbolEntry, sub_sub_sub_cancel_left, norm_sub_rev]
  exact he

end HeunSpectralTrees.Operator
