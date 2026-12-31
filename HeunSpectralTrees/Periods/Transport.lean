module

public import HeunSpectralTrees.Periods.Kernel
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Parameter differentiation along a fixed projected path

For a path z and a base parameter t the inverse gap is U = 1 / (z - t).
The density B at the base point need only be absolutely integrable.
A compact disk estimate applies to all orders, including at the tails.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open MeasureTheory Filter Metric Set
open scoped Topology

def pathMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

def transportFactor (a : ℂ) (n : ℕ) (t s u : ℂ) :=
  rising a n * u^n * ((1 - (s-t)*u) ^ (-a - (n : ℂ)))

def transportTerm (a : ℂ) (n : ℕ) (t : ℂ) (U B : ℝ → ℂ) (s : ℂ) (x : ℝ) :=
  transportFactor a n t s (U x) * B x

def transportIntegral (a t : ℂ) (U B : ℝ → ℂ) (s : ℂ) :=
  ∫ x, transportTerm a 0 t U B s x ∂pathMeasure

variable {R : ℝ} {t s u : ℂ} {U B : ℝ → ℂ}

theorem transport_slit (hR : 0 < R) (hs : s ∈ closedBall t (1/(2*R))) (hu : ‖u‖ ≤ R) :
    1 - (s-t)*u ∈ Complex.slitPlane := by
  apply Complex.ball_one_subset_slitPlane
  rw [mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, norm_mul]
  rw [mem_closedBall, dist_eq_norm, le_div_iff₀ (by positivity : 0 < 2*R)] at hs
  exact (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_lt (by linarith)

theorem transportFactor_derivative (a : ℂ) (n : ℕ)
    (h : 1 - (s-t)*u ∈ Complex.slitPlane) :
    HasDerivAt (fun y => transportFactor a n t y u)
      (transportFactor a (n+1) t s u) s := by
  have hd := ((((hasDerivAt_id' s).sub_const t).mul_const u).const_sub 1).cpow_const
    (c := -a - (n : ℂ)) h
  apply (hd.const_mul (rising a n * u^n)).congr_deriv
  rw [transportFactor, rising_succ, pow_succ, Nat.cast_succ]
  rw [show -a - ((n : ℂ) + 1) = -a - (n : ℂ) - 1 by ring]
  ring

theorem transportFactor_bound (a t : ℂ) (n : ℕ) (hR : 0 < R) :
    ∃ L : ℝ, ∀ s ∈ closedBall t (1/(2*R)), ∀ u : ℂ, ‖u‖ ≤ R →
      ‖transportFactor a n t s u‖ ≤ L := by
  let K := closedBall t (1/(2*R)) ×ˢ closedBall (0 : ℂ) R
  have hc : ContinuousOn (fun p : ℂ × ℂ => transportFactor a n t p.1 p.2) K := by
    intro p hp
    have h := transport_slit hR hp.1 (show ‖p.2‖ ≤ R by
      have hv := hp.2
      rwa [mem_closedBall, dist_zero_right] at hv)
    unfold transportFactor
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul (by fun_prop) ?_)
    exact ContinuousAt.cpow (by fun_prop) continuousAt_const h
  obtain ⟨L,hL⟩ := ((isCompact_closedBall t (1/(2*R))).prod
    (isCompact_closedBall (0 : ℂ) R)).exists_bound_of_continuousOn hc
  exact ⟨L, fun s hs u hu => hL (s,u) ⟨hs, mem_closedBall.mpr (by rwa [dist_zero_right])⟩⟩

theorem transportTerm_measurable (a : ℂ) (n : ℕ) (hR : 0 < R)
    (hU : ContinuousOn U (Ioo 0 1)) (hb : ∀ x ∈ Ioo (0 : ℝ) 1, ‖U x‖ ≤ R)
    (hB : Integrable B pathMeasure) (hs : s ∈ closedBall t (1/(2*R))) :
    AEStronglyMeasurable (transportTerm a n t U B s) pathMeasure := by
  have hf : ContinuousOn (fun x => transportFactor a n t s (U x)) (Ioo 0 1) := by
    unfold transportFactor
    exact (continuousOn_const.mul (hU.pow n)).mul
      ((continuousOn_const.sub (continuousOn_const.mul hU)).cpow continuousOn_const
        fun x hx => transport_slit hR hs (hb x hx))
  exact (hf.aestronglyMeasurable measurableSet_Ioo).mul hB.aestronglyMeasurable

theorem transportTerm_bound (a t : ℂ) (n : ℕ) (hR : 0 < R)
    (hb : ∀ x ∈ Ioo (0 : ℝ) 1, ‖U x‖ ≤ R) (hB : Integrable B pathMeasure) :
    ∃ L : ℝ → ℝ, Integrable L pathMeasure ∧
      ∀ᵐ x ∂pathMeasure, ∀ s ∈ closedBall t (1/(2*R)), ‖transportTerm a n t U B s x‖ ≤ L x := by
  obtain ⟨L, hL⟩ := transportFactor_bound a t n hR
  refine ⟨fun x => L * ‖B x‖, hB.norm.const_mul L, ?_⟩
  filter_upwards [show Ioo (0 : ℝ) 1 ∈ ae pathMeasure from ae_restrict_mem measurableSet_Ioo]
    with x hx
  intro s hs
  rw [transportTerm, norm_mul]
  exact mul_le_mul_of_nonneg_right (hL s hs _ (hb x hx)) (norm_nonneg _)

end HeunSpectralTrees.Periods
