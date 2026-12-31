module

public import HeunSpectralTrees.Periods.RayStart
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Primitive of the differential period over the moving point -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {t w : ℂ} {Q : ℂ[X]} {r R : ℝ} {G F P : ℂ → ℂ}

def startEta (k : ℕ) (t : ℂ) (F : ℂ → ℂ) (u : ℂ) :=
  F (t+u^k)

theorem start_eta_primitive (hk : 0 < k) (hr : r ≤ 1) (hR : r ≤ R)
    (hf : ∀ z ∈ closedBall t R, AnalyticAt ℂ F z) :
    ∃ P : ℂ → ℂ, P 0 = 0 ∧
      ∀ u ∈ ball (0:ℂ) r, HasDerivAt P (startEta k t F u) u := by
  have hd : DifferentiableOn ℂ (startEta k t F) (ball (0:ℂ) r) := by
    intro u hu
    rw [mem_ball,dist_zero_right] at hu
    have hv : t+u^k ∈ closedBall t R := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_pow]
      exact (pow_le_of_le_one (norm_nonneg _) (hu.le.trans hr) hk.ne').trans (hu.le.trans hR)
    have hz : DifferentiableAt ℂ (fun z : ℂ => t + z^k) u := by fun_prop
    exact ((hf _ hv).differentiableAt.comp u hz).differentiableWithinAt
  exact hd.isExactOn_ball.with_val_at 0 0

theorem start_eta_integral (hG : G t ^ k = w-t) (hgr : ‖G t‖ < r)
    (hP₀ : P 0 = 0) (hP : ∀ u ∈ ball (0:ℂ) r, HasDerivAt P (startEta k t F u) u) :
    ∫ x, tipEta k w G F t x ∂pathMeasure = P (G t) := by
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
  have he : ∫ x, tipEta k w G F t x ∂pathMeasure = ∫ x in (0:ℝ)..1, deriv P (p x)*G t := by
    rw [intervalIntegral.integral_of_le zero_le_one,← restrict_Ioo_eq_restrict_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [(hP _ (hi x (mem_uIcc_of_le hx.1.le hx.2.le))).deriv,
      tipEta,tipZ,startEta,show p x = (x:ℂ)*G t from rfl,mul_pow,hG]
    ring
  rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp [p,hP₀]

variable {γ : ℝ → ℂ} {x : ℝ}

theorem ray_eta_derivative (hγ : Geometry.IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hx : 0 < x)
    (hf : ∀ z ∈ closedBall t R, AnalyticAt ℂ F z ∧ Q.eval z*F z ^ k = 1)
    (hc : γ x ∈ ball t R) (hr : 0 < r) (hs : ‖γ x-t‖ < r^k)
    (hP : ∀ u ∈ ball (0:ℂ) r, HasDerivAt P (startEta k t F u) u) :
    HasDerivAt (P ∘ rayRoot γ F) ((k:ℂ)⁻¹ * (1/(γ x-t))) x := by
  obtain ⟨hu,he,hd'⟩ := rayRoot_data hγ hk hd hQ hm hx hf hc
  have hu' : rayRoot γ F x ∈ ball 0 r := by
    rw [mem_ball,dist_zero_right,← pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hk.ne',
      ← norm_pow,hu]
    exact hs
  have hz := (hγ.differentiableAt hk hd hm hx).hasDerivAt
  have hv := (hd'.hasDerivAt.fun_pow k).unique ((hz.sub_const t).congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hx,hγ.2.1.continuousAt.eventually (isOpen_ball.mem_nhds hc)]
      with u h₁ h₂
    exact (rayRoot_data hγ hk hd hQ hm h₁ hf h₂).1))
  apply ((hP _ hu').comp x hd'.hasDerivAt).congr_deriv
  rw [startEta,hu,add_sub_cancel,← hu]
  have hkn : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have ht : rayRoot γ F x ^ k ≠ 0 := hu.trans_ne (sub_ne_zero.mpr (hγ.regular hk hd hm hx).1)
  apply mul_left_cancel₀ (mul_ne_zero hkn ht)
  calc
    _ = rayRoot γ F x * F (γ x) *
        ((k:ℂ) * rayRoot γ F x ^ (k-1) * deriv (rayRoot γ F) x) := by
      rw [← pow_sub_one_mul hk.ne' (rayRoot γ F x)]
      ring
    _ = 1 := by rw [hv,he,inv_mul_cancel₀ (hγ.velocity_ne_zero hk hd hQ hm hx)]
    _ = _ := by field_simp

end HeunSpectralTrees.Periods
