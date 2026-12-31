module
public import HeunSpectralTrees.Velocity.Regular
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Absolute continuity and integration by parts on one turn. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Velocity
open MeasureTheory Filter Set Real Topology

variable {f fθ ft g gθ gt : ℝ → ℝ → ℝ}

theorem angle_deriv (hf : Regular f fθ ft) (t : ℝ) : ∀ᵐ w ∂turn,
    deriv (fun y => f t (2*π*y)) w = fθ t (2*π*w)*(2*π) := by
  filter_upwards [hf.ae t] with w hw
  have hd : HasDerivAt (fun y : ℝ => 2*π*y) (2*π) w := by
    simpa using (hasDerivAt_id' w).const_mul (2*π)
  exact (hw.1.comp w hd).deriv

theorem angle_abs (hf : Regular f fθ ft) (t : ℝ) :
    AbsolutelyContinuousOnInterval (fun w => f t (2*π*w)) 0 1 := by
  have hl : LipschitzWith ‖2*π‖₊ (fun w : ℝ => 2*π*w) := lipschitzWith_smul _
  exact ((hf.lipschitz t).choose_spec.comp hl).lipschitzOnWith.absolutelyContinuousOnInterval

theorem angle_meas (hf : Regular f fθ ft) (t : ℝ) :
    AEStronglyMeasurable (fun w => fθ t (2*π*w)) turn := by
  refine ((measurable_deriv (f t)).comp
    (show Continuous (fun w : ℝ => 2*π*w) by fun_prop).measurable).aestronglyMeasurable.congr ?_
  filter_upwards [hf.ae t] with w hw using hw.1.deriv

theorem angle_bdd (hf : Regular f fθ ft) (t : ℝ) :
    ∃ L, ∀ᵐ w ∂turn, ‖fθ t (2*π*w)‖ ≤ L := by
  obtain ⟨L,_,hl⟩ := hf.loc t
  refine ⟨L,?_⟩
  filter_upwards [mem_turn] with w hw
  rw [norm_eq_abs]
  exact (hl.self_of_nhds w hw).1

theorem angleInt (hf : Regular f fθ ft) (t : ℝ) :
    IntervalIntegrable (fun w => fθ t (2*π*w)) volume 0 1 := by
  obtain ⟨L,hL⟩ := angle_bdd hf t
  exact int_angle.mpr ((integrable_const L).mono' (angle_meas hf t) hL)

theorem productInt (hf : Regular f fθ ft) (hg : Regular g gθ gt) (t : ℝ) :
    IntervalIntegrable (fun w => fθ t (2*π*w)*g t (2*π*w)) volume 0 1 :=
  (angleInt hf t).mul_continuousOn (cont hg t).continuousOn

theorem angle_zero (hf : Regular f fθ ft) (t : ℝ) :
    (∫ w in (0:ℝ)..1, fθ t (2*π*w)) = 0 := by
  have h := (angle_abs hf t).integral_deriv_eq_sub
  rw [mul_one,mul_zero,show f t (2*π) = f t 0 by simpa using hf.period t 0,sub_self,
    mean_turn,integral_congr_ae (angle_deriv hf t),integral_mul_const] at h
  rw [mean_turn]
  exact (mul_eq_zero.mp h).resolve_right (by positivity)

theorem parts (hf : Regular f fθ ft) (hg : Regular g gθ gt) (s t : ℝ) :
    (∫ w, fθ s (2*π*w)*g t (2*π*w) ∂turn) =
      -(∫ w, f s (2*π*w)*gθ t (2*π*w) ∂turn) := by
  have h := (angle_abs hf s).integral_mul_deriv_eq_deriv_mul (angle_abs hg t)
  rw [mul_one,mul_zero,show f s (2*π) = f s 0 by simpa using hf.period s 0,
    show g t (2*π) = g t 0 by simpa using hg.period t 0,sub_self,zero_sub,
    mean_turn,mean_turn] at h
  have h₁ : (fun w => f s (2*π*w)*deriv (fun y => g t (2*π*y)) w) =ᵐ[turn]
      fun w => f s (2*π*w)*gθ t (2*π*w)*(2*π) := by
    filter_upwards [angle_deriv hg t] with w hw
    rw [hw,mul_assoc (f s _) (gθ t _) (2*π)]
  have h₂ : (fun w => deriv (fun y => f s (2*π*y)) w*g t (2*π*w)) =ᵐ[turn]
      fun w => fθ s (2*π*w)*g t (2*π*w)*(2*π) := by
    filter_upwards [angle_deriv hf s] with w hw
    rw [hw,mul_right_comm]
  rw [integral_congr_ae h₁,integral_congr_ae h₂,integral_mul_const,integral_mul_const] at h
  apply mul_right_cancel₀ (show 2*π ≠ 0 by positivity)
  rw [neg_mul,h,neg_neg]

end HeunSpectralTrees.Velocity
