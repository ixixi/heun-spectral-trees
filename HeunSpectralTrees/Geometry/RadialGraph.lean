module

public import HeunSpectralTrees.Geometry.RadialInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Analytic parametrization of a level line by the radius -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {F : ℂ → ℂ} {b : ℂ} {x : ℝ}

theorem level_inverse (h : AnalyticAt ℂ F b) (ht : (b*deriv F b).im < 0)
    (hx : 0 < x) (he : ‖b‖ = x) :
    ∃ w : ℝ → ℂ, w x = b ∧ AnalyticAt ℝ w x ∧ (deriv F b * deriv w x).im < 0 ∧
      ∀ᶠ y in 𝓝 x, ‖w y‖ = y ∧ (F (w y)).re = (F b).re := by
  obtain ⟨W,h₀,ha,hd,hW⟩ := inverse_imaginary h ht
  let A := fun t : ℝ => ‖W t‖ ^ 2
  have ha' : AnalyticAt ℝ A 0 := (ha.contDiffAt.norm_sq ℝ).analyticAt
  have h₁ : deriv A 0 < 0 := by
    rw [show deriv A 0 = _ from hd.norm_sq.deriv,h₀]
    exact mul_neg_of_pos_of_neg (by norm_num) (inverse_radial_sign ht)
  have h₂ : A 0 = x ^ 2 := by rw [show A 0 = ‖W 0‖ ^ 2 from rfl,h₀,he]
  let B := ha'.hasStrictDerivAt.localInverse A _ 0 h₁.ne
  have hb : AnalyticAt ℝ B (A 0) := ha'.analyticAt_localInverse h₁.ne
  have hb' : HasDerivAt B (deriv A 0)⁻¹ (A 0) :=
    (ha'.hasStrictDerivAt.to_localInverse h₁.ne).hasDerivAt
  have hb₀ : B (A 0) = 0 := (ha'.hasStrictDerivAt.eventually_left_inverse h₁.ne).self_of_nhds
  have hb₁ : ∀ᶠ r in 𝓝 (A 0), A (B r) = r := ha'.hasStrictDerivAt.eventually_right_inverse h₁.ne
  rw [h₂] at hb hb' hb₀ hb₁
  let g := fun t : ℝ => B (t^2)
  have hg : g x = 0 := hb₀
  have hag : AnalyticAt ℝ g x := hb.comp (f := fun t => t^2) (analyticAt_id.pow 2)
  have hdg : HasDerivAt g ((deriv A 0)⁻¹ * (2*x)) x := by
    have hh : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
      simpa using hasDerivAt_pow 2 x
    exact hb'.comp (h := fun t : ℝ => t^2) x hh
  have ht' : Tendsto g (𝓝 x) (𝓝 0) := hg ▸ hag.continuousAt.tendsto
  have h₃ : W (g x) = b := by rw [hg,h₀]
  rw [← hg] at ha hd
  refine ⟨W ∘ g,h₃,ha.comp hag,?_,?_⟩
  · have hn : deriv F b ≠ 0 := by intro he; simp [he] at ht
    rw [(hd.scomp x hdg).deriv,Complex.real_smul,mul_left_comm,← mul_assoc (deriv F b),
      mul_inv_cancel₀ hn,one_mul,Complex.mul_I_im,Complex.ofReal_re]
    exact mul_neg_of_neg_of_pos (inv_lt_zero.mpr h₁) (by positivity)
  · have hx' : Tendsto (fun t : ℝ => t^2) (𝓝 x) (𝓝 (x^2)) := (continuousAt_id.pow 2).tendsto
    filter_upwards [ht'.eventually hW,hx'.eventually hb₁,Ioi_mem_nhds hx] with y hy hy' hpos
    change ‖W (g y)‖ ^ 2 = y ^ 2 at hy'
    refine ⟨?_,?_⟩
    · change ‖W (g y)‖ = y
      exact (sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ y from le_of_lt hpos)).mp hy'
    · rw [Function.comp_apply,hy,Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]

end HeunSpectralTrees.Geometry
