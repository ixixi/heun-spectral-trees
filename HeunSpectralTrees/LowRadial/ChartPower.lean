module

public import HeunSpectralTrees.Geometry.Labelled
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Bounds on powers of the inverse chart near both endpoints of the edge -/

namespace HeunSpectralTrees.LowRadial
open Set Geometry
noncomputable section

variable {k m : ℕ} {a b d L : ℝ}

theorem weighted_growth (hk : 0 < k) (hm : 2 ≤ m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hL : 0 ≤ L)
    (h : a * d^k ≤ L^k * (a+b)^(k+1)) :
    a^(m-1) * d ≤ L * (a+b)^m := by
  have hn : 1 ≤ (m-1)*k := Nat.mul_pos (by omega) hk
  let n := (m-1)*k-1
  have he : (m-1)*k = n+1 := by unfold n;omega
  have he' : n+(k+1) = m*k := by
    have hh : m*k = (m-1)*k + k := by rw [← Nat.succ_mul];congr 1;omega
    omega
  apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
  rw [mul_pow,← pow_mul,he,pow_succ,mul_assoc,mul_pow,← pow_mul,← he',pow_add]
  calc
    _ ≤ (a+b)^n * (L^k * (a+b)^(k+1)) := mul_le_mul
      (pow_le_pow_left₀ ha (le_add_of_nonneg_right hb) _) h (by positivity) (by positivity)
    _ = _ := by ring

theorem chart_power_bound {X : Fin (k+1) → ℂ} {z : ℂ} {f : ℂ → ℂ}
    (hk : 0 < k) (hm : 2 ≤ m) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (hx : ∀ i, ‖X i‖ ≤ b) (hd : DifferentiableAt ℂ f z)
    (he : ‖f z‖ * ‖deriv f z‖^k ≤ L^k * ‖(rootPolynomial X).eval (f z)‖) :
    ‖deriv (fun z => f z ^ m) z‖ ≤ (m:ℝ) * L * (1+b)^m * (1 + ‖f z ^ m‖) := by
  have hq : ‖(rootPolynomial X).eval (f z)‖ ≤ (‖f z‖ + b)^(k+1) := by
    rw [eval_rootPolynomial,norm_prod]
    refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg (f z-X i))
      (fun i _ => (norm_sub_le _ _).trans (add_le_add_right (hx i) ‖f z‖))).trans_eq ?_
    simp
  have hv := weighted_growth hk hm (norm_nonneg _) hb (norm_nonneg _) hL
    (he.trans (mul_le_mul_of_nonneg_left hq (by positivity)))
  have hg : (‖f z‖+b)^m ≤ (1+b)^m * (1+‖f z‖^m) := by
    rcases le_total ‖f z‖ 1 with hh|hh
    · exact (pow_le_pow_left₀ (by positivity) (add_le_add_left hh b) _).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
    · have hv' : ‖f z‖+b ≤ (1+b)*‖f z‖ := by nlinarith
      exact (pow_le_pow_left₀ (by positivity) hv' _).trans (by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  rw [(hd.hasDerivAt.fun_pow m).deriv,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_natCast,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hg hL))
    (Nat.cast_nonneg m)).trans_eq (by ring)

end
end HeunSpectralTrees.LowRadial
