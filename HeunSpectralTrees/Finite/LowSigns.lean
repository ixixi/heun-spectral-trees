module

public import HeunSpectralTrees.Finite.Low
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Soundness of the exact sign test and the trigonometric table. -/

namespace HeunSpectralTrees.Finite.Low

open Real

noncomputable def val (a : RootPair) : ℝ := (a.1 : ℝ) + (a.2 : ℝ) * √2

theorem val_add (a b : RootPair) : val (add a b) = val a + val b := by
  simp only [val, add, Int.cast_add]
  ring

theorem val_mul (a b : RootPair) : val (mul a b) = val a * val b := by
  simp only [val, mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  have h : (√2 : ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination -(a.2 : ℝ) * (b.2 : ℝ) * h

private theorem signs_same (a b : ℝ) (h : 0 ≤ a*b) :
    (a+b < 0 ↔ a+b*√2 < 0) ∧ (0 < a+b ↔ 0 < a+b*√2) := by
  have hr : (0 : ℝ) < √2 := by positivity
  rcases lt_trichotomy b 0 with hb|hb|hb
  · have ha : a ≤ 0 := le_of_not_gt (fun hp => (mul_neg_of_pos_of_neg hp hb).not_ge h)
    have hbr := mul_neg_of_neg_of_pos hb hr
    constructor <;> constructor <;> intro <;> linarith
  · simp [hb]
  · have ha : 0 ≤ a := le_of_not_gt (fun hn => (mul_neg_of_neg_of_pos hn hb).not_ge h)
    have hbr := mul_pos hb hr
    constructor <;> constructor <;> intro <;> linarith

private theorem signs_opposite (a b : ℝ) (h : a*b < 0) :
    (a*(a*a-2*b*b) < 0 ↔ a+b*√2 < 0) ∧
    (0 < a*(a*a-2*b*b) ↔ 0 < a+b*√2) := by
  have hneg := mul_neg_of_neg_of_pos h (show (0 : ℝ) < √2 by positivity)
  have hp : 0 < a * (a-b*√2) := by nlinarith [sq_nonneg a]
  have hsq : (√2 : ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
  have he : a*(a*a-2*b*b) = (a+b*√2) * (a * (a-b*√2)) := by
    linear_combination a*b^2 * hsq
  rw [he]
  constructor
  · simpa using (mul_lt_mul_iff_left₀ (b := a+b*√2) (c := 0) hp)
  · simpa using (mul_lt_mul_iff_left₀ (b := 0) (c := a+b*√2) hp)

theorem sign_spec (x : RootPair) :
    (sign x = .lt ↔ val x < 0) ∧ (sign x = .gt ↔ 0 < val x) := by
  obtain ⟨a,b⟩ := x
  let c : ℤ := if 0 ≤ a*b then a+b else a*(a*a-2*b*b)
  have hs : (c < 0 ↔ val (a,b) < 0) ∧ (0 < c ↔ 0 < val (a,b)) := by
    unfold c val
    split
    · rename_i h
      have h' : 0 ≤ (a : ℝ) * b := by exact_mod_cast h
      exact_mod_cast signs_same (a : ℝ) (b : ℝ) h'
    · rename_i h
      have h' : (a : ℝ) * b < 0 := by exact_mod_cast lt_of_not_ge h
      exact_mod_cast signs_opposite (a : ℝ) (b : ℝ) h'
  rw [← hs.1, ← hs.2]
  change ((if c < 0 then Ordering.lt else if c = 0 then .eq else .gt) = .lt ↔ c < 0) ∧
    ((if c < 0 then Ordering.lt else if c = 0 then .eq else .gt) = .gt ↔ 0 < c)
  clear hs
  split_ifs <;> simp <;> omega

noncomputable def angle (k : ℕ) : ℝ := π / k

theorem sin_pos {k : ℕ} (hk : k = 3 ∨ k = 4) : 0 < Real.sin (angle k) := by
  rcases hk with rfl|rfl <;> norm_num [angle, Real.sin_pi_div_three, Real.sin_pi_div_four]

private theorem sin_reduce (j : ℤ) (k : ℕ) (hk : 0 < k) :
    Real.sin ((j : ℝ) * angle k) =
      Real.sin ((((j % (2*(k : ℤ))).toNat : ℕ) : ℝ) * angle k) := by
  have hmod : 0 ≤ j % (2*(k : ℤ)) := Int.emod_nonneg _ (by omega)
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hmod, Int.emod_def j, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  rw [← Real.sin_sub_int_mul_two_pi _ (j / (2*(k : ℤ)))]
  congr 1
  unfold angle
  field_simp

private theorem small_three (n : ℕ) : n < 6 →
    val (match n with
      | 1 | 2 => (1,0)
      | 4 | 5 => (-1,0)
      | _ => (0,0)) * Real.sin (angle 3) = Real.sin (n * angle 3) := by
  intro hn
  have h2 : Real.sin (2 * (π/3)) = Real.sin (π/3) := by
    rw [show 2 * (π/3) = π - π/3 by ring, Real.sin_pi_sub]
  have h4 : Real.sin (4 * (π/3)) = -Real.sin (π/3) := by
    rw [show 4 * (π/3) = π/3 + π by ring, Real.sin_add_pi]
  have h5 : Real.sin (5 * (π/3)) = -Real.sin (π/3) := by
    rw [show 5 * (π/3) = 2*π - π/3 by ring, Real.sin_two_pi_sub]
  interval_cases n <;> norm_num [angle, val, h2, h4, h5, show 3 * (π/3) = π by ring]

private theorem small_four (n : ℕ) : n < 8 →
    val (match n with
      | 1 | 3 => (1,0)
      | 2 => (0,1)
      | 5 | 7 => (-1,0)
      | 6 => (0,-1)
      | _ => (0,0)) * Real.sin (angle 4) = Real.sin (n * angle 4) := by
  intro hn
  have h2 : Real.sin (2 * (π/4)) = 1 := by
    rw [show 2 * (π/4) = π / 2 by ring, Real.sin_pi_div_two]
  have h3 : Real.sin (3 * (π/4)) = Real.sin (π/4) := by
    rw [show 3 * (π/4) = π - π/4 by ring, Real.sin_pi_sub]
  have h5 : Real.sin (5 * (π/4)) = -Real.sin (π/4) := by
    rw [show 5 * (π/4) = π/4 + π by ring, Real.sin_add_pi]
  have h6 : Real.sin (6 * (π/4)) = -1 := by
    rw [show 6 * (π/4) = π/2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have h7 : Real.sin (7 * (π/4)) = -Real.sin (π/4) := by
    rw [show 7 * (π/4) = 2*π - π/4 by ring, Real.sin_two_pi_sub]
  interval_cases n <;> norm_num [angle, val, h2, h3, h5, h6, h7,
    show 4 * (π/4) = π by ring] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem sine_spec {k : ℕ} (hk : k = 3 ∨ k = 4) (j : ℤ) :
    val (sine k j) * Real.sin (angle k) = Real.sin (j * angle k) := by
  rw [sin_reduce j k (by omega)]
  have h := Int.emod_lt_of_pos j (show 0 < 2 * (k : ℤ) by omega)
  rcases hk with rfl|rfl
  · exact small_three ((j % (2*(3 : ℤ))).toNat) (by omega)
  · exact small_four ((j % (2*(4 : ℤ))).toNat) (by omega)

theorem sine_ratio {k : ℕ} (hk : k = 3 ∨ k = 4) (j : ℤ) :
    val (sine k j) = Real.sin (j * angle k) / Real.sin (angle k) :=
  (eq_div_iff (sin_pos hk).ne').mpr (sine_spec hk j)

end HeunSpectralTrees.Finite.Low
