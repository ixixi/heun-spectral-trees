module

public import HeunSpectralTrees.Selection.ZeroMeasures
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith

/-!
# The moving zero belongs to the auxiliary support

Outside the support the transform is differentiable. At a simple moving
zero away from the leading roots its k-th power cannot have derivative
equal to one after multiplication by the leading polynomial.
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology Metric

namespace HeunSpectralTrees.Selection

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {w : ℂ}

theorem hasDerivAt_cauchy (hw : w ∉ μ.support) :
    HasDerivAt (cauchy μ) (∫ x, (-1 : ℂ) / (w-x)^2 ∂μ) w := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (Measure.isOpen_compl_support.mem_nhds hw)
  have hdist (x : ℂ) (hx : x ∈ μ.support) (z : ℂ) (hz : z ∈ ball w (r/2)) :
      r/2 ≤ ‖z-x‖ := by
    have h₁ : r ≤ dist x w := not_lt.mp fun h ↦ hsub (mem_ball.mpr h) hx
    have h₂ := mem_ball.mp hz
    have h₃ := dist_triangle x z w
    rw [← dist_eq_norm, dist_comm z x]
    linarith
  have hi : Integrable (fun x ↦ 1 / (w-x)) μ := by
    refine Integrable.mono' (integrable_const (r/2)⁻¹) (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [μ.support_mem_ae] with x hx
    rw [one_div, norm_inv]
    have hl := hdist x hx w (mem_ball_self (half_pos hr))
    exact (inv_le_inv₀ ((half_pos hr).trans_le hl) (half_pos hr)).mpr hl
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x : ℂ ↦ 1 / (z-x)) (F' := fun z x ↦ (-1 : ℂ)/(z-x)^2)
    (bound := fun _ ↦ ((r/2)^2)⁻¹) (ball_mem_nhds w (half_pos hr))
    (.of_forall fun _ ↦ by apply Measurable.aestronglyMeasurable; fun_prop) hi (by apply Measurable.aestronglyMeasurable; fun_prop)
    (by
      filter_upwards [μ.support_mem_ae] with x hx
      intro z hz
      rw [norm_div, norm_neg, norm_one, norm_pow, one_div]
      have hl := hdist x hx z hz
      exact (inv_le_inv₀ (pow_pos ((half_pos hr).trans_le hl) _) (pow_pos (half_pos hr) _)).mpr
        (pow_le_pow_left₀ (half_pos hr).le hl _))
    (integrable_const _)
    (by
      filter_upwards [μ.support_mem_ae] with x hx
      intro z hz
      have hne := norm_pos_iff.mp ((half_pos hr).trans_le (hdist x hx z hz))
      simpa only [one_div] using ((hasDerivAt_id' z).sub_const x).fun_inv hne)
  exact hd.2

theorem moving_zero_mem_support {k : ℕ} {Q : ℂ[X]} (hk : 1 < k) (hq : Q.eval w ≠ 0)
    (he : ∀ᵐ z ∂volume, Q.eval z * cauchy μ z ^ k = z-w) : w ∈ μ.support := by
  by_contra hw
  have hc : ContinuousOn (cauchy μ) μ.supportᶜ :=
    fun _ hz ↦ (hasDerivAt_cauchy hz).continuousAt.continuousWithinAt
  have hl : ContinuousOn (fun z ↦ Q.eval z * cauchy μ z ^ k) μ.supportᶜ :=
    Q.continuous.continuousOn.mul (hc.pow k)
  have hfun : (fun z ↦ Q.eval z * cauchy μ z ^ k) =ᶠ[𝓝 w] fun z ↦ z-w := by
    have h₁ := Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℂ))
      (g := fun z ↦ z-w) (ae_restrict_of_ae he) Measure.isOpen_compl_support hl
      (continuous_id.sub continuous_const).continuousOn
    filter_upwards [Measure.isOpen_compl_support.mem_nhds hw] with z hz
    exact h₁ hz
  have h0 : cauchy μ w = 0 := by
    have h := hfun.eq_of_nhds
    rw [sub_self] at h
    exact eq_zero_of_pow_eq_zero (n := k) ((mul_eq_zero.mp h).resolve_left hq)
  have hd : HasDerivAt (fun z ↦ Q.eval z * cauchy μ z ^ k) 0 w := by
    simpa only [h0, zero_pow (Nat.sub_ne_zero_of_lt hk), zero_pow (by omega : k ≠ 0),
      mul_zero, zero_mul, add_zero] using!
      (Q.hasDerivAt w).fun_mul ((hasDerivAt_cauchy hw).fun_pow k)
  exact zero_ne_one ((hd.congr_of_eventuallyEq hfun.symm).unique
    ((hasDerivAt_id' w).sub_const w))

end HeunSpectralTrees.Selection
