module

public import HeunSpectralTrees.Geometry.SlitLimit
public import HeunSpectralTrees.Geometry.InnerPositive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A moving primitive on a bounded inner patch -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {H : ℂ → ℂ} {b : ℂ} {R : ℝ}

theorem open_innerPatch (R : ℝ) : IsOpen (innerPatch R) := open_innerSlit.inter isOpen_ball

theorem innerPatch_star (hR : 1 < R) : ∃ a, StarConvex ℝ a (innerPatch R) := by
  let r := (R-1)/2
  have hr : 0 < r := half_pos (sub_pos.mpr hR)
  refine ⟨1+(r:ℂ),(star_innerSlit hr).inter ((convex_ball (0:ℂ) R).starConvex ?_)⟩
  rw [mem_ball,dist_zero_right,← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (add_pos zero_lt_one hr)]
  unfold r
  linarith

theorem small_dilation_analytic (hH : AnalyticAt ℂ H 0) (hR : 0 < R) :
    ∀ᶠ b in 𝓝 (0:ℂ), ∀ z ∈ ball (0:ℂ) R, AnalyticAt ℂ H (b*z) := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp hH.eventually_analyticAt
  filter_upwards [ball_mem_nhds (0:ℂ) (div_pos hr hR)] with b hb z hz
  apply h
  rw [mem_ball,dist_zero_right] at hb hz ⊢
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hz.le (norm_nonneg _)).trans_lt ((lt_div_iff₀ hR).mp hb)

theorem perturbed_primitive (hk : 0 < k) (m : ℕ) (hR : 1 < R)
    (ha : ∀ z ∈ ball (0:ℂ) R, AnalyticAt ℂ H (b*z)) :
    ∃ F : ℂ → ℂ, (∀ z ∈ innerPatch R, HasDerivAt F (perturbedForm k m H b z) z) ∧
      Tendsto F (𝓝[innerSlit] 1) (𝓝 0) := by
  obtain ⟨a,hstar⟩ := innerPatch_star hR
  have hd : DifferentiableOn ℂ (perturbedForm k m H b) (innerPatch R) := by
    intro z hz
    have h := innerSlit_sub hz.1
    have h₁ := (hasDerivAt_id' z).differentiableAt
    have h₂ : DifferentiableAt ℂ (innerForm k m) z :=
      ((h₁.inv (Complex.slitPlane_ne_zero h)).const_sub 1).cpow_const
        (innerSlit_inv hz.1) |>.mul (h₁.cpow_const h)
    exact (h₂.mul ((ha _ hz.2).differentiableAt.comp z
      ((hasDerivAt_id' z).const_mul b).differentiableAt)).differentiableWithinAt
  obtain ⟨F,hF⟩ := star_primitive (open_innerPatch R) hstar hd
  have hc := (ha 1 (by rwa [mem_ball,dist_zero_right,norm_one])).continuousAt
  rw [mul_one] at hc
  obtain ⟨c,hc'⟩ := bounded_slit_limit
    (((show ∀ᶠ z in 𝓝[innerSlit] 1, z ∈ innerPatch R from innerPatch_limit hR).mono hF).and
      (perturbedForm_small hk m hc))
  refine ⟨fun w => F w-c,fun z hz => (hF z hz).sub_const _,?_⟩
  simpa only [sub_self] using hc'.sub_const c

end HeunSpectralTrees.Geometry
