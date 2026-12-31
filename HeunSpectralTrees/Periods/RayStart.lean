module

public import HeunSpectralTrees.Periods.RayPrimitive
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Integrating a primitive on an outgoing geodesic at the moving end -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {t : ℂ} {Q : ℂ[X]} {γ : ℝ → ℂ} {r R s x : ℝ} {G F P : ℂ → ℂ}

def rayRoot (γ : ℝ → ℂ) (F : ℂ → ℂ) (u : ℝ) := (deriv γ u)⁻¹ / F (γ u)

theorem rayRoot_data (hγ : Geometry.IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hx : 0 < x)
    (hf : ∀ z ∈ closedBall t R, AnalyticAt ℂ F z ∧ Q.eval z*F z ^ k = 1)
    (hc : γ x ∈ ball t R) :
    rayRoot γ F x ^ k = γ x-t ∧ rayRoot γ F x * F (γ x) = (deriv γ x)⁻¹ ∧
      DifferentiableAt ℝ (rayRoot γ F) x := by
  obtain ⟨ha,hp⟩ := hf (γ x) (ball_subset_closedBall hc)
  have hn := hγ.velocity_ne_zero hk hd hQ hm hx
  have ht : F (γ x) ^ k ≠ 0 := right_ne_zero_of_mul (hp.trans_ne one_ne_zero)
  have hf' : F (γ x) ≠ 0 := by intro h; apply ht; rw [h,zero_pow hk.ne']
  refine ⟨?_,div_mul_cancel₀ _ hf',?_⟩
  · rw [rayRoot,div_pow,inv_pow,div_eq_iff ht]
    apply mul_right_cancel₀ (pow_ne_zero k hn)
    rw [inv_mul_cancel₀ (pow_ne_zero k hn),mul_right_comm, hγ.arclength hk hd hQ hm hx,hp]
  · exact ((hγ.acceleration hk hd hm hx).inv hn).div
      (ha.differentiableAt.hasDerivAt.comp x (hγ.differentiableAt hk hd hm hx).hasDerivAt).differentiableAt hf'

theorem ray_start_derivative (hγ : Geometry.IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hx : 0 < x)
    (hf : ∀ z ∈ closedBall t R, AnalyticAt ℂ F z ∧ Q.eval z*F z ^ k = 1)
    (hc : γ x ∈ ball t R) (hr : 0 < r) (hs : ‖γ x-t‖ < r^k)
    (hP : ∀ u ∈ ball (0:ℂ) r, HasDerivAt P (startForm k t F u) u) :
    HasDerivAt (P ∘ rayRoot γ F) 1 x := by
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
  rw [startForm,hu,add_sub_cancel,← hu]
  calc
    _ = rayRoot γ F x * F (γ x) *
        ((k:ℂ) * rayRoot γ F x ^ (k-1) * deriv (rayRoot γ F) x) := by
      rw [← pow_sub_one_mul hk.ne' (rayRoot γ F x)]
      ring
    _ = _ := by rw [hv,he,inv_mul_cancel₀ (hγ.velocity_ne_zero hk hd hQ hm hx)]

end HeunSpectralTrees.Periods
