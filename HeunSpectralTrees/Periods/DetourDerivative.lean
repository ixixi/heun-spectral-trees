module

public import HeunSpectralTrees.Periods.ChordTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The radial primitive differentiated along the moved chord -/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {t s v : ℂ} {u : ℂ} {x : ℝ}

theorem movedChord_derivative (hk : 2 ≤ k) (ht : t ≠ 0) (hu : chord v u ≠ 0)
    (h : chordShift k v t s u ∈ Complex.slitPlane) :
    (k : ℂ) * movedChord k v t s u ^ (k - 1) * deriv (movedChord k v t s) u =
      - (s * deriv (detourW k v t) u) := by
  have hp := (movedChord_analytic ht hu h).differentiableAt.hasDerivAt.fun_pow k
  have hw := ((detourW_analytic k v t u ht).differentiableAt.hasDerivAt.const_mul s).const_sub 1
  apply hp.unique
  apply hw.congr_of_eventuallyEq
  filter_upwards [(chord_analytic v u).continuousAt.eventually_ne hu] with z hz
  exact movedChord_power hk ht s hz

private theorem detour_identity {g S W dS dW : ℂ} (hk : 2 ≤ k) (hs : s ≠ 0)
    (hg : g ≠ 0) (hW : W ≠ 0) (hS : S ≠ 0)
    (he : S ^ k = 1 - s*W) (hd : (k : ℂ) * S ^ (k-1) * dS = -(s*dW)) :
    (s*g)⁻¹ * dS = (k : ℂ)⁻¹ * (S*W/g / (W⁻¹ - s) * (-dW / W^2)) := by
  have hq : W⁻¹ - s = S^k / W := by rw [he, sub_div, one_div, mul_div_cancel_right₀ _ hW]
  have h₁ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h₂ : S^k = S^(k-1)*S := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [hq, h₂]
  field_simp
  linear_combination hd

theorem detour_differential (hk : 2 ≤ k) (hv : ‖v‖ = 1) (hb : v ^ 2 ≠ 1) (ht : t ≠ 0)
    (hs : s ≠ 0) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hR : rootRegion k Q (detourW k v t x)) (h : chordShift k v t s x ∈ Complex.slitPlane) :
    radialDensity k Q s (movedChord k v t s x) * deriv (movedChord k v t s) x =
    (k : ℂ)⁻¹ * pathDensity s (detourZ k v t)
      (shiftedLift k t s (detourZ k v t) (detourY k Q v t)) x := by
  have hu := chord_ne_zero hv hb hx
  have hw := detourW_ne hk hv hb ht hx
  have hg := hR.nonzero (by omega : 0 < k)
  have hp := movedChord_power hk ht s hu
  have hn : movedChord k v t s x ≠ 0 := mul_ne_zero hu
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero h)))
  have hz : deriv (detourZ k v t) x =
      -deriv (detourW k v t) (x : ℂ) / detourW k v t x ^ 2 :=
    ((detourW_analytic k v t x ht).differentiableAt.hasDerivAt.inv hw).comp_ofReal.deriv
  have hy : shiftedLift k t s (detourZ k v t) (detourY k Q v t) x =
      movedChord k v t s x * detourW k v t x / rootFactor k Q (detourW k v t x) := by
    rw [shiftedLift, detourY, movedChord, chordShift_eq hk hv hb ht hx]
    ring
  have he := detour_identity hk hs hg hw hn hp (movedChord_derivative hk ht hu h)
  rw [pathDensity, hz, hy, radialDensity, hp, sub_sub_cancel, mul_div_cancel_left₀ _ hs]
  exact he

end HeunSpectralTrees.Periods
