module

public import HeunSpectralTrees.Periods.OmegaArc
public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Ring

/-! # An additive primitive for the regular part at the normalized end -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t w : ℂ} {r : ℝ} {P : ℂ → ℂ}

theorem terminalRadius.omega_primitive (h : terminalRadius k Q t r)
    (hk : 0 < k) :
    ∃ P : ℂ → ℂ, P 0 = 0 ∧
      ∀ v ∈ ball (0:ℂ) r, HasDerivAt P (dslope (endFactor k Q t) 0 v) v := by
  have hd : DifferentiableOn ℂ (endFactor k Q t) (ball (0:ℂ) r) := by
    intro v hv
    have he := h.2 v hv 1 (right_mem_Icc.mpr zero_le_one)
    simp only [ofReal_one,one_mul] at he
    exact (endFactor_analytic hk he.1 (he.2 _ (mem_closedBall_self zero_le_one))).differentiableAt.differentiableWithinAt
  exact ((Complex.differentiableOn_dslope (ball_mem_nhds _ h.1)).mpr hd).isExactOn_ball.with_val_at 0 0

theorem endAction_value (h : terminalRadius k Q t r) (hk : 0 < k)
    (hw : ‖w‖ < r) (h₀ : P 0 = 0)
    (hP : ∀ v ∈ ball (0:ℂ) r, HasDerivAt P (dslope (endFactor k Q t) 0 v) v) :
    endAction k Q w t = log w + P w := by
  have he := h.2 w (mem_ball.mpr (by rwa [dist_zero_right]))
  have hi : IntervalIntegrable (endRegular k Q w t) volume 0 1 :=
    (endRegular_continuous hk he (mem_closedBall_self zero_le_one)).intervalIntegrable_of_Icc
      zero_le_one
  have hd (x : ℝ) (hx : x ∈ uIcc 0 1) :
      HasDerivAt (fun u : ℝ => P (u*w)) (endRegular k Q w t x) x := by
    rw [uIcc_of_le zero_le_one] at hx
    have hu : (x:ℂ)*w ∈ ball 0 r := by
      rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hx.2) hw
    rw [endRegular,mul_comm]
    exact (hP _ hu).comp x (h := fun u : ℝ => (u:ℂ)*w)
      (by simpa using ((hasDerivAt_id' x).ofReal_comp.mul_const w))
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_of_le zero_le_one,← restrict_Ioo_eq_restrict_Ioc] at hv
  rw [endAction,pathMeasure,hv]
  simp [h₀]

end HeunSpectralTrees.Periods
