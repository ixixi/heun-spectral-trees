module

public import HeunSpectralTrees.Selection.ZeroMeasures
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# Reciprocal root probabilities of the polynomial on a line

Reflection in the dimension d pads any degree drop with zeros. All
measures are probabilities and their supports stay in one closed disk.
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Metric Real

namespace HeunSpectralTrees.Selection

variable {p : ℂ[X]} {d : ℕ} {r : ℝ} {z : ℂ}

theorem reciprocal_eval (hp : p.natDegree ≤ d) (hz : z ≠ 0) :
    (p.reflect d).eval (z⁻¹) * z^d = p.eval z := by
  let := invertibleOfNonzero hz
  simpa only [invOf_eq_inv, eval₂_id] using
    eval₂_reflect_mul_pow (RingHom.id ℂ) z d p hp

theorem reciprocal_degree (hp : p.natDegree ≤ d) (hp₀ : p.eval 0 ≠ 0) :
    (p.reflect d).natDegree = d := by
  refine le_antisymm (natDegree_reflect_le.trans (max_le le_rfl hp)) ?_
  apply le_natDegree_of_ne_zero
  rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
  exact hp₀

theorem reciprocal_leading (hp : p.natDegree ≤ d) (hp₀ : p.eval 0 ≠ 0) :
    (p.reflect d).leadingCoeff = p.eval 0 := by
  rw [leadingCoeff, reciprocal_degree hp hp₀, coeff_reflect, revAt_le le_rfl,
    Nat.sub_self, coeff_zero_eq_eval_zero]

theorem reciprocal_roots_subset (hp : p.natDegree ≤ d) (hr : 0 < r)
    (hne : ∀ z : ℂ, ‖z‖ < r → p.eval z ≠ 0) :
    (p.reflect d).rootSet ℂ ⊆ closedBall 0 r⁻¹ := by
  intro x hx
  rw [mem_rootSet, coe_aeval_eq_eval] at hx
  rw [mem_closedBall, dist_zero_right]
  by_contra! h
  have hx₀ := norm_pos_iff.mp ((inv_pos.mpr hr).trans h)
  have ht : ‖x⁻¹‖ < r := by
    rw [norm_inv, ← inv_inv r]
    exact (inv_lt_inv₀ (norm_pos_iff.mpr hx₀) (inv_pos.mpr hr)).mpr h
  apply hne _ ht
  rw [← reciprocal_eval hp (inv_ne_zero hx₀), inv_inv, hx.2, zero_mul]

theorem reciprocal_log_difference (hd : 0 < d) (hp : p.natDegree ≤ d)
    (hp₀ : p.eval 0 ≠ 0) (hz : z ≠ 0) (hv : p.eval z ≠ 0) :
    log ‖p.eval z‖ / d - log ‖p.eval 0‖ / d =
      log ‖z‖ + logKernel (zeroMeasure (p.reflect d)) z⁻¹ := by
  have hd' := reciprocal_degree hp hp₀
  have hpos : 0 < (p.reflect d).natDegree := hd'.symm ▸ hd
  have hprod := reciprocal_eval hp hz
  have hne : (p.reflect d).eval z⁻¹ ≠ 0 := by
    intro he
    rw [he, zero_mul] at hprod
    exact hv hprod.symm
  have hlog := log_eval_div_leadingCoeff hpos hne
  rw [reciprocal_leading hp hp₀, hd', norm_div,
    log_div (norm_ne_zero_iff.mpr hne) (norm_ne_zero_iff.mpr hp₀)] at hlog
  rw [logKernel_zeroMeasure hpos, ← hprod, norm_mul, norm_pow, log_mul
    (norm_ne_zero_iff.mpr hne) (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)), log_pow,
    ← sub_div, div_eq_iff (Nat.cast_ne_zero.mpr hd.ne')]
  linarith

end HeunSpectralTrees.Selection
