module

public import HeunSpectralTrees.Main.OutgoingPrimitive
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! # The normalized primitive extends to the tip by segment integration -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator
open MeasureTheory Filter Topology Metric Bornology Set

variable {k : ℕ} (A : Operator k)

def rayIntegral (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∫ x in (0:ℝ)..1, F (x*w) * w

theorem in_unit_segment {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(x:ℂ)*w‖ ≤ 1 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact (mul_le_of_le_one_right hx.1 hw).trans hx.2

theorem rayIntegral_continuous {F : ℂ → ℂ}
    (h : ∀ w : ℂ, ‖w‖ ≤ 1 → ContinuousAt F w) :
    ContinuousOn (rayIntegral F) (closedBall (0:ℂ) 1) := by
  have hc : ContinuousOn F (closedBall (0:ℂ) 1) :=
    fun w hw => (h w (by simpa only [mem_closedBall,dist_zero_right] using hw)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hc
  intro w hw
  rw [mem_closedBall,dist_zero_right] at hw
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (F:=fun u : ℂ => fun x : ℝ => F (x*u) * u) (bound:=fun _ => C) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    rw [mem_closedBall,dist_zero_right] at hu
    have hg : ContinuousOn (fun x : ℝ => F (x*u) * u) (Icc 0 1) := by
      intro x hx
      have hmu : Continuous (fun y : ℝ => (y:ℂ)*u) := by fun_prop
      exact (((h _ (in_unit_segment hx hu)).comp' (f:=fun y : ℝ => (y:ℂ)*u) (x:=x) hmu.continuousAt).mul
        continuousAt_const).continuousWithinAt
    rw [uIoc_of_le zero_le_one]
    exact (hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with u hu
    rw [mem_closedBall,dist_zero_right] at hu
    rw [uIoc_of_le zero_le_one]
    refine Eventually.of_forall fun x hx => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans
      (hC _ (by rw [mem_closedBall,dist_zero_right]; exact in_unit_segment (Ioc_subset_Icc_self hx) hu))
  · rw [uIoc_of_le zero_le_one]
    refine Eventually.of_forall fun x hx => ?_
    exact ((h _ (in_unit_segment (Ioc_subset_Icc_self hx) hw)).comp_continuousWithinAt
      (show ContinuousWithinAt (fun u : ℂ => (x:ℂ)*u) _ w by fun_prop)).mul
        continuousWithinAt_id

theorem rayIntegral_eq {F P : ℂ → ℂ} (hp : P 0 = 0)
    (hd : ∀ u ∈ ball (-1:ℂ) 2, HasDerivAt P (F u) u)
    (hc : ContinuousOn F (ball (-1:ℂ) 2))
    {w : ℂ} (hw : w ∈ ball (-1:ℂ) 2) : rayIntegral F w = P w := by
  have h₀ : (0:ℂ) ∈ ball (-1:ℂ) 2 := in_outer_ball (by norm_num) zero_ne_one
  have hh (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : (x:ℂ)*w ∈ ball (-1:ℂ) 2 := by
    simpa only [smul_zero,zero_add,Complex.real_smul] using
      (convex_ball (-1:ℂ) 2) h₀ hw (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
  have hi : IntervalIntegrable (fun x : ℝ => F (x*w)*w) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact ((hc.comp (show ContinuousOn (fun x : ℝ => (x:ℂ)*w) (Icc 0 1) by fun_prop)
      (fun x hx => hh x hx)).mul continuousOn_const).integrableOn_compact isCompact_Icc
  have he (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun y : ℝ => P (y*w)) (F (x*w)*w) x := by
    rw [uIcc_of_le zero_le_one] at hx
    have hmul : HasDerivAt (fun y : ℂ => y*w) w x := by
      simpa using (hasDerivAt_id' (x:ℂ)).mul_const w
    exact ((hd _ (hh x hx)).comp (x:ℂ) hmul).comp_ofReal
  simpa only [rayIntegral,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,hp,sub_zero]
    using intervalIntegral.integral_eq_sub_of_hasDerivAt he hi

theorem outgoing_slope_continuous_at
    {t : ℂ} (ha : ∀ w ∈ Metric.ball (-1:ℂ) 2, AnalyticAt ℂ (A.outgoing t) w)
    (hb : ∀ w : ℂ, ‖w‖ ≤ 1 →
      AnalyticAt ℂ A.branchValue (w/t) ∧ ‖A.branchValue (w/t) - 1‖ < 1/2) :
    ∀ w : ℂ, ‖w‖ ≤ 1 → ContinuousAt (dslope (A.outgoing t) 0) w := by
  intro w hw
  by_cases h : w = 0
  · subst w
    exact continuousAt_dslope_same.mpr (ha _ (in_outer_ball hw zero_ne_one)).differentiableAt
  rw [continuousAt_dslope_of_ne h]
  have hp : 0 < ((k:ℂ)⁻¹).re := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.ofReal_re]
    exact inv_pos.mpr (Nat.cast_pos.mpr A.pos)
  have hh : 0 ≤ (1-w).re := by
    rw [Complex.sub_re,Complex.one_re]; exact sub_nonneg.mpr (w.re_le_norm.trans hw)
  exact ((Complex.continuousAt_cpow_const_of_re_pos (.inl hh) hp).comp'
    (continuousAt_const.sub (continuousAt_id' w))).mul
    ((hb w hw).1.continuousAt.comp' (f:=fun u : ℂ => u/t) (x:=w) (by fun_prop))

theorem outgoing_slope_continuous :
    ∀ᶠ t in cobounded ℂ, ∀ w : ℂ, ‖w‖ ≤ 1 → ContinuousAt (dslope (A.outgoing t) 0) w := by
  filter_upwards [A.outgoing_analytic,A.branchValue_uniform 1] with t ha hb
  exact A.outgoing_slope_continuous_at ha hb

end HeunSpectralTrees.Operator
