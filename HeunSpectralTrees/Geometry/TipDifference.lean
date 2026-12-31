module

public import HeunSpectralTrees.Geometry.TipScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Difference equation at a cancelled mark -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k n : ℕ} {a p : ℂ}

/-- Difference quotient for two scaled ratios satisfying the algebraic
relation between their n-th and k-th powers. -/
theorem tip_difference {X Y R S P T D : ℂ}
    (hx : X^n = R^k * P) (hy : Y^n = S^k * T) (hD : P-T = (X-Y)*D)
    (hn : P * velocitySlope k R S ≠ 0) :
    R-S = (X-Y)*((velocitySlope n X Y - S^k * D) / (P * velocitySlope k R S)) := by
  rw [← mul_div_assoc]
  apply (eq_div_iff hn).mpr
  have h : (R-S)*velocitySlope k R S = R^k - S^k := (Commute.all R S).mul_geom_sum₂ _
  have h' : (X-Y)*velocitySlope n X Y = X^n - Y^n := (Commute.all X Y).mul_geom_sum₂ _
  rw [mul_left_comm,h,mul_sub (X-Y),h',hx,hy,mul_left_comm (X-Y),← hD]
  ring

theorem tip_gradient {X Y R S A : ℂ} (c : ℂ) (hr : R ≠ 0) (hs : S ≠ 0)
    (h : R-S = (X-Y)*A) :
    (X/R-c*X)-(Y/S-c*Y) = (X-Y)*(1/R-Y*A/(R*S)-c) := by
  field_simp
  linear_combination -Y * h

theorem tip_critical (hk : 0 < k) (hn : 0 < n) (hp : p ≠ 0)
    (he : a^n = ((n:ℂ)/k)^k * p) :
    let c := (n:ℂ)/k
    let B := p * velocitySlope k c c
    B ≠ 0 ∧ 1/c - a*((velocitySlope n a a - c^k * 0)/B)/(c*c) - (k:ℂ)/n = -1 := by
  intro c B
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : c ≠ 0 := div_ne_zero hn' hk'
  have hB : B = p * ((k:ℂ)*c^(k-1)) := by unfold B; rw [velocitySlope_self]
  have hne : B ≠ 0 := by
    rw [hB]
    exact mul_ne_zero hp (mul_ne_zero hk' (pow_ne_zero _ hc))
  refine ⟨hne,?_⟩
  have hh : a * velocitySlope n a a = B * (c*c) := by
    rw [velocitySlope_self,hB,mul_left_comm,← pow_succ',Nat.sub_add_cancel hn,he]
    change (n:ℂ) * (c^k * p) = _
    rw [← pow_sub_one_mul hk.ne' c]
    have h₁ : (k:ℂ)*c = n := mul_div_cancel₀ _ hk'
    linear_combination -p * c^(k-1) * c * h₁
  rw [mul_zero,sub_zero,← mul_div_assoc,hh,mul_div_cancel_left₀ _ hne,
    div_self (mul_ne_zero hc hc),show 1/c = (k:ℂ)/n by rw [one_div]; exact inv_div _ _]
  ring

end HeunSpectralTrees.Geometry
