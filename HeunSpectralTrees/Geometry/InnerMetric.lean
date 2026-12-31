module

public import HeunSpectralTrees.Geometry.CollisionDiameter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inner metric at a leading root -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {Q P : Polynomial ℂ} {ξ b : ℂ}

/-- The arclength scale for the change of variable z = ξ + b w. -/
def collisionScale (k m : ℕ) (P : Polynomial ℂ) (ξ b : ℂ) : ℝ :=
  ‖b‖ ^ collisionExponent k m / ‖P.eval ξ‖ ^ (1/(k:ℝ))

theorem collisionScale_pos (k m : ℕ) (hp : P.eval ξ ≠ 0) (hb : b ≠ 0) :
    0 < collisionScale k m P ξ b :=
  div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hb) _)
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hp) _)

theorem collisionScale_zero (hk : 0 < k) (hm : m < k) (P : Polynomial ℂ) (ξ : ℂ) :
    Tendsto (collisionScale k m P ξ) (𝓝 0) (𝓝 0) := by
  have h := ((show Tendsto id (𝓝 (0:ℂ)) (𝓝 0) from tendsto_id).norm.rpow_const
    (Or.inr (collisionExponent_pos hk hm).le)).div_const (‖P.eval ξ‖ ^ (1/(k:ℝ)))
  rw [norm_zero,Real.zero_rpow (collisionExponent_pos hk hm).ne',zero_div] at h
  exact h

def collisionFactor (k : ℕ) (P : Polynomial ℂ) (ξ z : ℂ) : ℝ :=
  ‖P.eval ξ‖ ^ (1/(k:ℝ)) / ‖P.eval z‖ ^ (1/(k:ℝ))

theorem inner_density (k m : ℕ) (w : ℂ) :
    density k (X^m) 1 w =
      ‖w-1‖ ^ (1/(k:ℝ)) * ‖w‖ ^ (-((m:ℝ)*(1/(k:ℝ)))) := by
  have he : (X:Polynomial ℂ)^m = (X-C (0:ℂ))^m * 1 := by simp
  simpa using density_at_factor he k 1 w

theorem collision_density (k : ℕ) (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : b ≠ 0) (w : ℂ) :
    density k Q (ξ+b) (ξ+b*w) * ‖b‖ =
      collisionScale k m P ξ b * collisionFactor k P ξ (ξ+b*w) * density k (X^m) 1 w := by
  have hb' := norm_pos_iff.mpr hb
  have hp' := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hp) (1/(k:ℝ))).ne'
  rw [density_at_factor h,inner_density,show ξ+b*w-(ξ+b) = b*(w-1) by ring,
    add_sub_cancel_left,norm_mul,norm_mul,Real.mul_rpow hb'.le (norm_nonneg _),
    Real.mul_rpow hb'.le (norm_nonneg _)]
  unfold collisionScale collisionFactor
  rw [show collisionExponent k m = (1 + 1/(k:ℝ)) + -(m*(1/(k:ℝ))) by
    unfold collisionExponent; ring,Real.rpow_add hb',Real.rpow_add hb',Real.rpow_one]
  rw [div_mul_div_cancel₀ hp']
  ring

theorem collision_factor_uniform (k : ℕ) (hp : P.eval ξ ≠ 0) (K : ℝ)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ b in 𝓝 (0:ℂ),
      ∀ w : ℂ, ‖w‖ ≤ K → |collisionFactor k P ξ (ξ+b*w)-1| < ε := by
  have hc : ContinuousAt (collisionFactor k P ξ) ξ := continuousAt_const.div
    ((P.continuous.norm.rpow_const (fun _ => Or.inr (by positivity :
      0 ≤ 1/(k:ℝ)))).continuousAt) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hp) _).ne'
  have h₀ : collisionFactor k P ξ ξ = 1 := div_self
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hp) _).ne'
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp hc ε he
  have hsmall : ∀ᶠ b : ℂ in 𝓝 0, ‖b‖ * K < r := by
    have ht : Tendsto (fun b : ℂ => ‖b‖ * K) (𝓝 0) (𝓝 (‖(0:ℂ)‖ * K)) :=
      (continuous_id.norm.mul continuous_const).tendsto _
    exact ht.eventually (gt_mem_nhds (by simpa using hr))
  filter_upwards [hsmall] with b hb w hw
  rw [← h₀,← Real.dist_eq]
  apply h
  rw [dist_eq_norm,add_sub_cancel_left,norm_mul]
  exact (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans_lt hb

end HeunSpectralTrees.Geometry
