module

public import HeunSpectralTrees.Geometry.InnerProfile
public import HeunSpectralTrees.Geometry.InnerGeodesic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The arclength equation after rescaling at a root -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {s : ℝ} {b : ℂ}

theorem innerRay_velocity (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0) (hb : b ≠ 0)
    (hg : IsShortestRay k Q (ξ+b) γ) (hs : 0 < s) :
    let w := innerRay k m P ξ b γ
    DifferentiableAt ℝ w s ∧ DifferentiableAt ℝ (deriv w) s ∧
    ((w s-1) / innerPolynomial m P ξ b (w s)) * deriv w s ^ k =
      P.eval ξ * b^m * (collisionScale k m P ξ b:ℂ)^k / b^(k+1) := by
  let σ := collisionScale k m P ξ b
  let w := innerRay k m P ξ b γ
  have hσ := collisionScale_pos k m hp hb
  have hdw (r) (hr : 0 < r) : HasDerivAt w ((σ:ℂ)*deriv γ (σ*r)/b) r := by
    have hh := (hg.differentiableAt hk hd hM (mul_pos hσ hr)).hasDerivAt.scomp r
      ((hasDerivAt_id' r).const_mul σ)
    rw [mul_one,Complex.real_smul] at hh
    exact (hh.sub_const ξ).div_const b
  refine ⟨(hdw s hs).differentiableAt,?_,?_⟩
  · have ha := (hg.acceleration hk hd hM (mul_pos hσ hs)).comp s
      (differentiableAt_const σ |>.mul differentiableAt_id)
    apply ((ha.const_mul (σ:ℂ)).div_const b).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with r hr
    exact (hdw r hr).deriv
  · change ((w s-1) / innerPolynomial m P ξ b (w s)) * deriv w s ^ k =
      P.eval ξ * b^m * (σ:ℂ)^k / b^(k+1)
    have hw : ξ + b*w s = γ (σ*s) := by
      unfold w innerRay
      rw [mul_div_cancel₀ _ hb,add_sub_cancel]
    have he : Q.eval (γ (σ*s)) = (w s)^m * P.eval (ξ+b*w s) * b^m := by
      rw [factor_eval h,← hw,add_sub_cancel_left,mul_pow]
      ring
    have hn := (hg.regular hk hd hM (mul_pos hσ hs)).2
    have h₁ : innerPolynomial m P ξ b (w s) = Q.eval (γ (σ*s)) / b^m / P.eval ξ := by
      rw [innerPolynomial,he,mul_div_cancel_right₀ _ (pow_ne_zero _ hb)]
    have h₂ : w s-1 = (γ (σ*s)-(ξ+b))/b := by
      rw [← hw,show ξ+b*w s-(ξ+b) = (w s-1)*b by ring,mul_div_cancel_right₀ _ hb]
    rw [h₁,h₂,(hdw s hs).deriv,div_pow,mul_pow,pow_succ]
    have h₃ := hg.arclength hk hd hQ hM (mul_pos hσ hs)
    change (γ (σ*s)-(ξ+b))*deriv γ (σ*s)^k = Q.eval (γ (σ*s)) at h₃
    change Q.eval (γ (σ*s)) ≠ 0 at hn
    field_simp [hn]
    rw [← h₃]
    ring

end HeunSpectralTrees.Geometry
