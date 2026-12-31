module

public import HeunSpectralTrees.Periods.Radial
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An explicit detour around the moving endpoint

Squaring the chord from a square root of a nontrivial deck multiplier
to one gives a path avoiding zero even for order two.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology Real

variable {k : ℕ} {v : ℂ} {x : ℝ}

def chord (v x : ℂ) := (x + (1-x)*v)^2

theorem chord_choice (hk : 2 ≤ k) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ v^2 ≠ 1 ∧ (v^2)^k = 1 := by
  let b := Complex.exp (2*π*Complex.I/k)
  have hb : IsPrimitiveRoot b k := Complex.isPrimitiveRoot_exp _ (by omega)
  let v := b ^ (2 : ℂ)⁻¹
  have h : v ^ 2 = b := by simpa only [Nat.cast_ofNat] using
    Complex.cpow_nat_inv_pow b (show 2 ≠ 0 by decide)
  refine ⟨v, ?_, h ▸ hb.ne_one hk, ?_⟩
  · have he := congrArg norm h
    rw [norm_pow, hb.norm'_eq_one (by omega)] at he
    nlinarith [norm_nonneg v]
  · rw [h]
    exact hb.pow_eq_one

@[simp] theorem chord_zero (v : ℂ) : chord v 0 = v^2 := by simp [chord]
@[simp] theorem chord_one (v : ℂ) : chord v 1 = 1 := by simp [chord]

theorem chord_analytic (v x : ℂ) : AnalyticAt ℂ (chord v) x :=
  (analyticAt_id.add ((analyticAt_const.sub analyticAt_id).mul analyticAt_const)).pow 2

theorem chord_norm_lt (hv : ‖v‖ = 1) (hb : v ^ 2 ≠ 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖chord v x‖ < 1 := by
  have h : (1 : ℂ) ≠ v := by rintro rfl; simp at hb
  have hn := norm_combo_lt_of_ne (norm_one (α := ℂ)).le hv.le h hx.1 (sub_pos.mpr hx.2)
    (add_sub_cancel _ _)
  rw [chord, norm_pow]
  refine pow_lt_one₀ (norm_nonneg _) ?_ (by decide)
  simpa only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, mul_one] using hn

theorem chord_ne_zero (hv : ‖v‖ = 1) (hb : v ^ 2 ≠ 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    chord v x ≠ 0 := by
  apply pow_ne_zero
  intro he
  have hh := eq_neg_of_add_eq_zero_left he
  have hn := congrArg norm hh
  rw [norm_neg, norm_mul, hv, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hx.1, abs_of_pos (sub_pos.mpr hx.2)] at hn
  have hx' : x = 1/2 := by linarith
  rw [hx'] at he
  push_cast at he
  have ht : v = -1 := by linear_combination 2 * he
  rw [ht] at hb
  norm_num at hb

theorem chord_norm_le (hv : ‖v‖ = 1) (hb : v ^ 2 ≠ 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖chord v x‖ ≤ 1 := by
  rcases hx.1.eq_or_lt with hx₀ | hx₀
  · subst x; simp [norm_pow, hv]
  rcases hx.2.eq_or_lt with hx₁ | hx₁
  · subst x; simp
  exact (chord_norm_lt hv hb ⟨hx₀,hx₁⟩).le

end HeunSpectralTrees.Periods
