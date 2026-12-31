module

public import HeunSpectralTrees.Geometry.TipSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sign of the logarithmic period at the antipode -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {θ ρ r s B a : ℝ} {V R : AnnularPair → ℂ} {A D C : ℂ → ℂ}
    {b L v : ℂ}


open scoped Real
variable {φ : ℝ} {B' : ℂ → ℂ}


theorem negative_linear_term {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h₀ : f 0 = 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 v))
    (hn : (v * deriv f 0).im < 0) :
    ∀ᶠ i in l, (f (u i)).im < 0 ∧ (u i * deriv f (u i)).im < 0 := by
  have h₁ := hv.mul (analytic_dslope_limit hf hb)
  have h₂ := hv.mul (hf.deriv.continuousAt.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin hb))
  have hs : ∀ᶠ i in l, 0 < ‖u i‖ := (hb.eventually self_mem_nhdsWithin).mono
    fun _ hi => norm_pos_iff.mpr hi
  have h₃ : Tendsto (fun i => f (u i)/(‖u i‖:ℂ)) l (𝓝 (v * deriv f 0)) := by
    apply h₁.congr'
    filter_upwards [hb.eventually self_mem_nhdsWithin] with i hi
    rw [unitDirection,div_mul_eq_mul_div,complex_dslope hi,h₀,sub_zero]
  have h₄ : Tendsto (fun i => u i * deriv f (u i)/(‖u i‖:ℂ)) l (𝓝 (v * deriv f 0)) := by
    apply h₂.congr'
    filter_upwards with i
    rw [Function.comp_apply,unitDirection,div_mul_eq_mul_div]
  exact (im_sign_of_scale h₃ hn hs).and (im_sign_of_scale h₄ hn hs)

theorem RootExpansion.shift_transverse
    (hx : RootExpansion k m P ξ V R ρ r D C) (hA : AnalyticAt ℂ A 0)
    (hk : 0 < k) (hp : P.eval ξ ≠ 0) (hα : collisionExponent k m = 1)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase (θ-π)))) :
    let f := rootBranch k m P ξ θ π A D C
    let g := rootBranch k m P ξ θ (-π) A D C
    ∀ᶠ i in l, (f (u i)-g (u i)).im < (A 0-A 0).im ∧
      (u i * (deriv f (u i)-deriv g (u i))).im < 0 := by
  let d := branchScale k m P ξ θ
  let F := fun b : ℂ => -angularRate * (d * (b*C b))
  have hh := hx.defect.analyticResidual
  have hf : AnalyticAt ℂ F 0 :=
    analyticAt_const.mul (analyticAt_const.mul (analyticAt_id.mul hh))
  have hg : F 0 = 0 := by simp [F]
  have hc := hx.defect.logarithmic hα
  rw [collisionUnit_zero k hp] at hc
  have hr : deriv F 0 = -angularRate * (d * (-1 / k)) := by
    have h := ((((hasDerivAt_id' (0:ℂ)).mul hh.differentiableAt.hasDerivAt).const_mul d).const_mul
      (-angularRate)).deriv
    simpa only [F,Pi.mul_apply,one_mul,zero_mul,add_zero,hc] using h
  have hn : (phase (θ-π) * deriv F 0).im < 0 := by
    let K := ‖P.eval ξ‖ ^ (1/(k:ℝ))
    have hK : 0 < K := Real.rpow_pos_of_pos (norm_pos_iff.mpr hp) _
    have he : phase (θ-π) * deriv F 0 = -angularRate * (↑(K⁻¹ / k : ℝ):ℂ) := by
      rw [hr,phase_sub,phase_pi,div_neg_eq_neg_div,div_one,
        show d = (K:ℂ)⁻¹ / phase θ from branchScale_one k m P ξ hα]
      push_cast
      have ht := phase_ne θ
      have hK' := Complex.ofReal_ne_zero.mpr hK.ne'
      have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp
    rw [he,angularRate,neg_mul,Complex.neg_im,Complex.mul_im,Complex.ofReal_im,
      mul_zero,zero_add,Complex.ofReal_re,Complex.mul_I_im,Complex.ofReal_re]
    exact neg_neg_of_pos (by positivity)
  have hw : Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase (θ-(-π)))) := by
    rwa [phase_sub,phase_neg_pi,← phase_pi,← phase_sub]
  dsimp only
  filter_upwards [negative_linear_term hf hg hb hv hn,hx.branch_analytic hA hb hv,
    hx.branch_analytic hA hb hw,hb.eventually self_mem_nhdsWithin] with i h₁ h₂ h₃ h₄
  have he : deriv F (u i) = _ := ((h₂.1.differentiableAt.hasDerivAt.sub
    h₃.1.differentiableAt.hasDerivAt).congr_of_eventuallyEq (show F =ᶠ[𝓝 (u i)] _ from by
      filter_upwards [eventually_ne_nhds (show u i ≠ 0 from h₄)] with b hb'
      exact (rootBranch_shift (P := P) (ξ := ξ) hα θ A D C hb').symm)).deriv
  rw [sub_self,Complex.zero_im,rootBranch_shift hα θ A D C h₄,← he]
  exact h₁

end HeunSpectralTrees.Geometry
