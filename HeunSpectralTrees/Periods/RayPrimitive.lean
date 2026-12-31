module

public import HeunSpectralTrees.Periods.RayArc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The pullback to a disk over the moving point -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {t w : ℂ} {Q : ℂ[X]} {r R : ℝ} {G F P : ℂ → ℂ}

def startForm (k : ℕ) (t : ℂ) (F : ℂ → ℂ) (u : ℂ) :=
  (k:ℂ)*u^k*F (t+u^k)

theorem start_primitive (hk : 0 < k) (hr : r ≤ 1) (hR : r ≤ R)
    (hf : ∀ z ∈ closedBall t R, AnalyticAt ℂ F z) :
    ∃ P : ℂ → ℂ, P 0 = 0 ∧
      ∀ u ∈ ball (0:ℂ) r, HasDerivAt P (startForm k t F u) u := by
  have hd : DifferentiableOn ℂ (startForm k t F) (ball (0:ℂ) r) := by
    intro u hu
    rw [mem_ball,dist_zero_right] at hu
    have hv : t+u^k ∈ closedBall t R := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_pow]
      exact (pow_le_of_le_one (norm_nonneg _) (hu.le.trans hr) hk.ne').trans (hu.le.trans hR)
    have hz : DifferentiableAt ℂ (fun z : ℂ => t + z^k) u := by fun_prop
    exact (((differentiableAt_const _).mul (differentiableAt_id.pow k)).mul
      ((hf _ hv).differentiableAt.comp u hz)).differentiableWithinAt
  exact hd.isExactOn_ball.with_val_at 0 0

theorem start_integral (hk : 0 < k) (hG : G t ^ k = w-t) (hgr : ‖G t‖ < r)
    (hP₀ : P 0 = 0) (hP : ∀ u ∈ ball (0:ℂ) r, HasDerivAt P (startForm k t F u) u) :
    tipAction k w G F t = P (G t) := by
  let p := fun x : ℝ => (x:ℂ)*G t
  have hi (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) : p x ∈ ball 0 r := by
    rw [uIcc_of_le zero_le_one] at hx
    rw [mem_ball,dist_zero_right,show p x = (x:ℂ)*G t from rfl,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hx.2) hgr
  have hp : DifferentiableOn ℂ P (ball 0 r) :=
    fun u hu => (hP u hu).differentiableAt.differentiableWithinAt
  have hd (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun x => P (p x)) (deriv P (p x)*G t) x := by
    have hc : HasDerivAt p (G t) x := by
      simpa [p] using (hasDerivAt_id' (x:ℂ)).mul_const (G t) |>.comp_ofReal
    exact (hP _ (hi x hx)).differentiableAt.hasDerivAt.comp x hc
  have hint : IntervalIntegrable (fun x => deriv P (p x)*G t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    have hc : Continuous p := by unfold p; fun_prop
    exact ((hp.deriv isOpen_ball).continuousOn.comp hc.continuousOn hi).mul continuousOn_const
  have he : tipAction k w G F t = ∫ x in (0:ℝ)..1, deriv P (p x)*G t := by
    rw [intervalIntegral.integral_of_le zero_le_one,← restrict_Ioo_eq_restrict_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [(hP _ (hi x (mem_uIcc_of_le hx.1.le hx.2.le))).deriv,
      tip_omega hk,tipOmega,tipZ,startForm,show p x = (x:ℂ)*G t from rfl,mul_pow,hG]
    ring
  rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp [p,hP₀]

end HeunSpectralTrees.Periods
