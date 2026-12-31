module

public import HeunSpectralTrees.Periods.PathPF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Moving the center of a path integral

The transported lift has the original end values at infinity. Its density
and all its parameter derivatives are obtained without moving the projected
curve.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t s b : ℂ} {z y : ℝ → ℂ} {x : ℝ}

def shiftFactor (t s : ℂ) (z : ℝ → ℂ) (x : ℝ) := 1 - (s-t) * invGap t z x

def shiftedLift (k : ℕ) (t s : ℂ) (z y : ℝ → ℂ) (x : ℝ) :=
  y x * shiftFactor t s z x ^ (k : ℂ)⁻¹

theorem shift_gap (s : ℂ) (hn : z x - t ≠ 0) :
    z x - s = (z x - t) * shiftFactor t s z x := by
  rw [shiftFactor, invGap]
  field_simp
  ring

theorem shifted_cover (s : ℂ) (hk : 2 ≤ k) (hn : z x - t ≠ 0)
    (hc : Q.eval (z x) * y x ^ k = z x - t) :
    Q.eval (z x) * shiftedLift k t s z y x ^ k = z x - s := by
  rw [shiftedLift, mul_pow, Complex.cpow_nat_inv_pow _ (by omega : k ≠ 0),
    ← mul_assoc, hc, ← shift_gap s hn]

theorem shifted_end (k : ℕ) (t s : ℂ) {l : Filter ℝ}
    (hz : Tendsto z l (cobounded ℂ))
    (hb : Tendsto (fun x => z x * y x) l (𝓝 b)) :
    Tendsto (fun x => z x * shiftedLift k t s z y x) l (𝓝 b) := by
  have hu : Tendsto (invGap t z) l (𝓝 0) :=
    tendsto_inv₀_cobounded.comp ((tendsto_sub_const_cobounded t).comp hz)
  have h₁ := (tendsto_const_nhds (x := (1 : ℂ))).sub
    ((tendsto_const_nhds (x := s-t)).mul hu)
  rw [mul_zero, sub_zero] at h₁
  have hc := h₁.cpow (tendsto_const_nhds (x := (k : ℂ)⁻¹)) Complex.one_mem_slitPlane
  simpa only [shiftedLift, shiftFactor, Complex.one_cpow, mul_one, mul_assoc] using hb.mul hc

theorem shifted_term (k n : ℕ) (y : ℝ → ℂ) (hn : z x - t ≠ 0) (hs : shiftFactor t s z x ≠ 0) :
    transportTerm (alpha k) n t (invGap t z) (pathDensity t z y) s x =
    rising (alpha k) n * invGap s z x ^ n * pathDensity s z (shiftedLift k t s z y) x := by
  unfold transportTerm transportFactor pathDensity shiftedLift
  rw [← shiftFactor, Complex.cpow_sub _ _ hs, Complex.cpow_natCast,
    show -alpha k = (k : ℂ)⁻¹ - 1 by unfold alpha; ring, Complex.cpow_sub _ _ hs,
    Complex.cpow_one, invGap, invGap, shift_gap s hn]
  simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]
  ring

variable {R : ℝ}

theorem shifted_integrable (k : ℕ) (hR : 0 < R)
    (hc : ContinuousOn (invGap t z) (Ioo 0 1))
    (hb : ∀ x ∈ Ioo (0 : ℝ) 1, ‖invGap t z x‖ ≤ R)
    (hn : ∀ x ∈ Ioo (0 : ℝ) 1, z x - t ≠ 0)
    (hi : Integrable (pathDensity t z y) pathMeasure) (hs : s ∈ ball t (1/(2*R))) :
    Integrable (pathDensity s z (shiftedLift k t s z y)) pathMeasure := by
  apply (transportTerm_integrable (alpha k) 0 hR hc hb hi (ball_subset_closedBall hs)).congr
  filter_upwards [show Ioo (0 : ℝ) 1 ∈ ae pathMeasure from ae_restrict_mem measurableSet_Ioo]
    with x hx
  have h₀ := Complex.slitPlane_ne_zero (transport_slit hR (ball_subset_closedBall hs) (hb x hx))
  simpa only [rising_zero, pow_zero, one_mul] using shifted_term k 0 y (hn x hx) (s := s) h₀

end HeunSpectralTrees.Periods
