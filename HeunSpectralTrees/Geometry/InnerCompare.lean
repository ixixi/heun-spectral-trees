module

public import HeunSpectralTrees.Geometry.AffineCost
public import HeunSpectralTrees.Geometry.InnerProper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform two-sided comparison of rescaled distances -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {Q P : Polynomial ℂ} {ξ b : ℂ} {r ε : ℝ}

def innerDistance (k m : ℕ) (x y : ℂ) : ℝ := distanceTo k (X^m) 1 x {y}

def rescaledDistance (k m : ℕ) (Q P : Polynomial ℂ) (ξ b x y : ℂ) : ℝ :=
  distanceTo k Q (ξ+b) (ξ+b*x) {ξ+b*y} / collisionScale k m P ξ b

theorem inner_triangle (hk : 0 < k) (hm : m < k) (x y z : ℂ) :
    innerDistance k m x z ≤ innerDistance k m x y + innerDistance k m y z :=
  plane_distanceTo_triangle hk (pow_ne_zero _ X_ne_zero) (inner_multiplicity hm) 1 x y z

theorem inner_continuous (hk : 0 < k) (hm : m < k) :
    Continuous (fun p : ℂ × ℂ => innerDistance k m p.1 p.2) :=
  plane_continuous_distanceTo hk (pow_ne_zero _ X_ne_zero) (inner_multiplicity hm) 1

theorem inner_factor_bound (hk : 0 < k) (hm : m < k) (hp : P.eval ξ ≠ 0)
    (r : ℝ) (he : 0 < ε) : ∀ᶠ b in 𝓝[≠] (0:ℂ),
      ∀ x y, innerDistance k m 1 x ≤ r → innerDistance k m x y ≤ r →
        1-ε ≤ collisionFactor k P ξ (ξ+b*y) ∧ collisionFactor k P ξ (ξ+b*y) ≤ 1+ε := by
  obtain ⟨R,_,hr⟩ := inner_distance_bound hk hm (r+r)
  filter_upwards [(collision_factor_uniform k hp R he).filter_mono nhdsWithin_le_nhds]
    with b hb x y hx hy
  have h := abs_lt.mp (hb y (hr y ((inner_triangle hk hm _ x _).trans (add_le_add hx hy))))
  constructor <;> linarith

theorem inner_upper (hk : 0 < k) (hm : m < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (r : ℝ) (he : 0 < ε) : ∀ᶠ b in 𝓝[≠] (0:ℂ),
      ∀ x y, innerDistance k m 1 x ≤ r → innerDistance k m x y < r →
        rescaledDistance k m Q P ξ b x y ≤ (1+ε) * innerDistance k m x y := by
  filter_upwards [inner_factor_bound hk hm hp r he,self_mem_nhdsWithin] with b hb hn x y hx hy
  have hc := collisionScale_pos k m hp (show b ≠ 0 from hn)
  unfold rescaledDistance innerDistance
  rw [div_le_iff₀ hc,mul_right_comm, mul_comm (1+ε)]
  refine affine_source hk (pow_ne_zero _ X_ne_zero) (inner_multiplicity hm)
    (mul_pos hc (by linarith)) ?_ hy
  intro w hw
  rw [collision_density k h hp hn]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb x w hx hw.le).2 hc.le) (density_nonneg _ _ _ _)

theorem inverse_collision_density (k : ℕ) (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : b ≠ 0) (he : ε < 1) (y : ℂ)
    (hc : 1-ε ≤ collisionFactor k P ξ (ξ+b*y)) :
    density k (X^m) 1 y * ‖b⁻¹‖ ≤ (collisionScale k m P ξ b * (1-ε))⁻¹ *
      density k Q (ξ+b) (ξ+b*y) := by
  have h₁ := collisionScale_pos k m hp hb
  have h₂ := norm_pos_iff.mpr hb
  rw [norm_inv,inv_mul_eq_div,le_div_iff₀ (mul_pos h₁ (sub_pos.mpr he))]
  apply (mul_le_mul_iff_left₀ h₂).mp
  rw [collision_density k h hp hb]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc h₁.le) (density_nonneg _ _ _ _))
  exact le_of_eq (by field_simp)

theorem inner_lower (hk : 0 < k) (hm : m < k)
    (hQ : Q ≠ 0) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hr : 0 < r) (he : 0 < ε) (he' : ε < 1) : ∀ᶠ b in 𝓝[≠] (0:ℂ),
      ∀ x y, innerDistance k m 1 x ≤ r →
        (1-ε)*min r (innerDistance k m x y) ≤ rescaledDistance k m Q P ξ b x y := by
  filter_upwards [inner_factor_bound hk hm hp r he,self_mem_nhdsWithin] with b hb hn x y hx
  have hne : b ≠ 0 := hn
  have hs := collisionScale_pos k m hp hne
  let a := -ξ/b
  have h₁ (w : ℂ) : a+b⁻¹*(ξ+b*w) = w := by unfold a; field_simp; ring
  have h₂ (w : ℂ) : ξ+b*(a+b⁻¹*w) = w := by unfold a; field_simp; ring
  have hc := inv_pos.mpr (mul_pos hs (sub_pos.mpr he'))
  have hcmp (z : ℂ) (hz : distanceTo k (X^m) 1 (a+b⁻¹*(ξ+b*x)) {a+b⁻¹*z} ≤ r) :
      density k (X^m) 1 (a+b⁻¹*z)*‖b⁻¹‖ ≤
        (collisionScale k m P ξ b * (1-ε))⁻¹ * density k Q (ξ+b) z := by
    rw [h₁] at hz
    have h₃ := inverse_collision_density k h hp hne he' (a+b⁻¹*z) (hb x _ hx hz).1
    rwa [h₂] at h₃
  have hh := affine_target hk hQ (pow_ne_zero _ X_ne_zero) hM
    (inner_multiplicity hm) hc hr hcmp (ξ+b*y)
  rw [h₁,h₁,inv_mul_eq_div,le_div_iff₀ (mul_pos hs (sub_pos.mpr he'))] at hh
  unfold rescaledDistance innerDistance
  rw [le_div_iff₀ hs]
  convert! hh using 1
  ring

end HeunSpectralTrees.Geometry
