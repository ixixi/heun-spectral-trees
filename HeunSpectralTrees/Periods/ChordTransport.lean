module

public import HeunSpectralTrees.Periods.Detour
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The radial coordinate on a transported detour
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {t s v : ℂ} {u : ℂ} {x : ℝ}

def chordShift (k : ℕ) (v t s u : ℂ) :=
  1 - (s-t) * (detourW k v t u / chord v u ^ k)

def movedChord (k : ℕ) (v t s u : ℂ) :=
  chord v u * chordShift k v t s u ^ (k : ℂ)⁻¹

theorem movedChord_power (hk : 2 ≤ k) (ht : t ≠ 0) (s : ℂ) (hu : chord v u ≠ 0) :
    movedChord k v t s u ^ k = 1 - s * detourW k v t u := by
  rw [movedChord, mul_pow, Complex.cpow_nat_inv_pow _ (show k ≠ 0 by omega), chordShift,
    detourW]
  field_simp
  ring

theorem chordShift_eq (hk : 2 ≤ k) (hv : ‖v‖ = 1) (hb : v ^ 2 ≠ 1) (ht : t ≠ 0)
    (hx : x ∈ Ioo (0 : ℝ) 1) (s : ℂ) :
    chordShift k v t s x = shiftFactor t s (detourZ k v t) x := by
  rw [chordShift, shiftFactor, invGap, detour_gap hk hv hb ht hx, inv_div]

theorem movedChord_analytic (ht : t ≠ 0) (hu : chord v u ≠ 0)
    (h : chordShift k v t s u ∈ Complex.slitPlane) :
    AnalyticAt ℂ (movedChord k v t s) u := by
  have he : AnalyticAt ℂ (chordShift k v t s) u :=
    analyticAt_const.sub (analyticAt_const.mul
      ((detourW_analytic k v t u ht).div ((chord_analytic v u).pow k) (pow_ne_zero _ hu)))
  exact (chord_analytic v u).mul (he.cpow analyticAt_const h)

theorem movedChord_end (k : ℕ) (v t s a : ℂ) (ha : chord v a ^ k = 1) :
    movedChord k v t s a = chord v a := by
  simp [movedChord, chordShift, detourW, ha]

theorem movedChord_norm (hk : 2 ≤ k) {u : ℂ}
    (hu : ‖chord v u‖ ≤ 1) (hn : ‖1 - chordShift k v t s u‖ ≤ 1/2) :
    ‖movedChord k v t s u‖ < 2 := by
  have h₁ : ‖chordShift k v t s u‖ ≤ 3 / 2 := by
    have hh := norm_sub_le (1 : ℂ) (1 - chordShift k v t s u)
    rw [sub_sub_cancel, norm_one] at hh
    linarith
  have h₂ : ‖movedChord k v t s u‖^k ≤ 3/2 := by
    rw [← norm_pow, movedChord, mul_pow, Complex.cpow_nat_inv_pow _ (by omega : k ≠ 0),
      norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)).trans h₁
  by_contra! h
  have h₃ : 2 ≤ ‖movedChord k v t s u‖^k :=
    h.trans (le_self_pow₀ (by linarith) (by omega))
  linarith

end HeunSpectralTrees.Periods
