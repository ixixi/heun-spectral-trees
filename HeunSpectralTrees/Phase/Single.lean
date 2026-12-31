module
public import HeunSpectralTrees.Phase.Odd
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A one-interval estimate by the endpoints of a convex quadratic. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase
open Real

def Single (a S : ℝ) : Prop :=
  ∀ (x y : ℝ), |x| ≤ 1 → |y| ≤ 1 → |x+y| ≤ 2*(1-a) → ‖response a x y‖ ≤ S

theorem even_poly {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) :
    ‖B₀ a+B₁ a‖ ≤ 1-(π*a)^2/6+(π*a)^4/120 := by
  rw [even_norm ha hu,div_le_iff₀ (mul_pos pi_pos ha)]
  linarith only [sin5 (mul_pos pi_pos ha).le]

theorem endpoint_pair {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |(x-y)/2| ≤ 1-|(x+y)/2| := by
  rw [abs_le] at hx hy
  rcases le_total 0 ((x-y)/2) with h|h <;>
    rcases le_total 0 ((x+y)/2) with g|g <;>
    first | rw [abs_of_nonneg h,abs_of_nonneg g]; linarith
          | rw [abs_of_nonneg h,abs_of_nonpos g]; linarith
          | rw [abs_of_nonpos h,abs_of_nonneg g]; linarith
          | rw [abs_of_nonpos h,abs_of_nonpos g]; linarith

theorem quadratic {h M D S H : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ H) (d : D ≤ S) (d₀ : 0 ≤ D)
    (h₂ : H^2*M^2+(1-H)^2*D^2 ≤ S^2) :
    h^2*M^2+(1-h)^2*D^2 ≤ S^2 := by
  have hD : D^2 ≤ S^2 := pow_le_pow_left₀ d₀ d _
  rcases (h₀.trans h₁).eq_or_lt with e|e
  · rw [show h = 0 by linarith]
    linarith only [hD]
  apply (mul_le_mul_iff_right₀ e).mp
  linarith only [mul_le_mul_of_nonneg_left h₂ h₀,
    mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr h₁),
    mul_nonneg (mul_nonneg (mul_nonneg h₀ e.le) (sub_nonneg.mpr h₁))
      (add_nonneg (sq_nonneg M) (sq_nonneg D))]

theorem single_of_pair {a S H M D : ℝ} (ha : 1-a ≤ H) (hm : ‖B₀ a+B₁ a‖ ≤ M)
    (hd : ‖B₀ a-B₁ a‖ ≤ D) (hds : D ≤ S) (hc : H^2*M^2+(1-H)^2*D^2 ≤ S^2) :
    Single a S := by
  intro x y hx hy hxy
  have hd₀ := (norm_nonneg _).trans hd
  have hM₀ := (norm_nonneg _).trans hm
  have h₀ : |(x+y)/2| ≤ H := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have h₁ := endpoint_pair hx hy
  apply le_of_sq_le_sq _ (hd₀.trans hds)
  rw [components,← sq_abs ((x+y)/2),← sq_abs ((x-y)/2)]
  refine le_trans ?_ (quadratic (abs_nonneg _) h₀ hds hd₀ hc)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm _) (sq_nonneg _))
    (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h₁ _)
      (pow_le_pow_left₀ (norm_nonneg _) hd _) (sq_nonneg _) (sq_nonneg _))

theorem single_large {a : ℝ} (ha : 19/100 ≤ a) (hu : a ≤ 1) : Single a (81/100) := by
  have ha' : 0 < a := by linarith
  refine single_of_pair (S := 81/100) (H := 81/100) (M := 98/100) (by linarith) ?_
    (odd_universal a) (by norm_num) (by norm_num)
  have hl : 1/2 ≤ π*a := by nlinarith [pi_gt_d2]
  have hh : π*a ≤ 3.15 := (mul_le_of_le_one_right pi_pos.le hu).trans pi_lt_d2.le
  have h1 : 1/4 ≤ (π*a)^2 := by nlinarith
  have h2 : (π*a)^2 ≤ 10 := by nlinarith
  refine (even_poly ha' hu).trans ?_
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (sq_nonneg (π*a))]

def sincUpper (l : ℝ) := 1-(3.14*l)^2/6+(3.14*l)^4/120

theorem single_cell {a l r S : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (hla : l ≤ a) (har : a ≤ r)
    (hr : r ≤ 19/100) (hd : 3.15*r/3 ≤ S)
    (hc : (1-l)^2*(sincUpper l)^2+l^2*(3.15*r/3)^2 ≤ S^2) : Single a S := by
  refine single_of_pair (H := 1-l) (M := sincUpper l) (by linarith) ?_ ?_ hd ?_
  · refine (even_poly ha (by linarith)).trans ?_
    have h₁ : 3.14*l ≤ π*a := mul_le_mul pi_gt_d2.le hla hl pi_pos.le
    have h₂ : π*a ≤ 1 := by nlinarith [pi_lt_d2]
    have h₃ := pow_le_pow_left₀ (by positivity : 0 ≤ 3.14*l) h₁ 2
    have h₄ : (π*a)^2 ≤ 1 := pow_le_one₀ (by positivity) h₂
    unfold sincUpper
    linarith only [mul_nonneg (sub_nonneg.mpr h₃)
      (by linarith : 0 ≤ 20-(π*a)^2-(3.14*l)^2)]
  · exact (odd_small ha.le).trans
      (div_le_div_of_nonneg_right (mul_le_mul pi_lt_d2.le har ha.le (by norm_num)) (by norm_num))
  · rwa [sub_sub_cancel]

end HeunSpectralTrees.Phase
