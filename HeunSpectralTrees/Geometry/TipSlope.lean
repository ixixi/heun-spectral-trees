module

public import HeunSpectralTrees.Geometry.TipExist
public import HeunSpectralTrees.Geometry.ResidueShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transversality of the two continued values in the nonresonant case -/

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


theorem RootExpansion.branch_endpoint
    (hx : RootExpansion k m P ξ V R ρ r D C) (hA : AnalyticAt ℂ A 0)
    (hk : 0 < k) (hm : m < k)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase (θ-a)))) :
    Tendsto (fun i => rootBranch k m P ξ θ a A D C (u i)) l (𝓝 (A 0)) := by
  have h := tendsto_nhds_of_tendsto_nhdsWithin hb
  obtain ⟨h₁,h₂⟩ := rayLog_weighted_limit (collisionExponent_pos hk hm) hb hv
  have h₃ := (h₁.mul (hx.defect.analytic.continuousAt.tendsto.comp h)).sub
    (h₂.mul (hx.defect.analyticResidual.continuousAt.tendsto.comp h))
  have h₄ := (hA.continuousAt.tendsto.comp h).sub (h₃.const_mul (branchScale k m P ξ θ))
  rw [zero_mul,zero_mul,sub_zero,mul_zero,sub_zero] at h₄
  apply h₄.congr'
  filter_upwards with i
  unfold rootBranch rootValue
  simp only [Function.comp_apply,mul_sub,mul_assoc]

theorem im_sign_of_scale {x : ι → ℂ} {σ : ι → ℝ} {c : ℂ}
    (hx : Tendsto (fun i => x i/(σ i:ℂ)) l (𝓝 c))
    (hc : c.im < 0) (hσ : ∀ᶠ i in l, 0 < σ i) :
    ∀ᶠ i in l, (x i).im < 0 := by
  filter_upwards [((Complex.continuous_im.tendsto _).comp hx).eventually_lt_const hc,hσ] with i hi hs
  rw [Function.comp_apply,Complex.div_ofReal_im,div_neg_iff] at hi
  exact hi.resolve_left (fun h => hs.not_ge h.2.le) |>.1

theorem angular_lower (hk : 0 < k) (hm : m < k)
    (ha : 0 < a) (ha' : collisionExponent k m * a < π) :
    (angularTerm k m a - angularTerm k m (-a)).im < 0 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos (collisionExponent_pos hk hm) ha) ha'
  have hd := heightFactor_pos hk hm
  simp only [angularTerm,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_add,phase,Complex.exp_ofReal_mul_I_im,mul_neg,neg_neg,Real.sin_neg]
  nlinarith [mul_pos hs hd]

theorem RootExpansion.power_transverse
    (hx : RootExpansion k m P ξ V R ρ r D C) (hA : AnalyticAt ℂ A 0)
    (hB : AnalyticAt ℂ B' 0)
    (hk : 0 < k) (hm : m < k) (hm' : 0 < m) (hp : P.eval ξ ≠ 0)
    (ha : 0 < a) (ha' : collisionExponent k m * a < π)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase (θ-a))))
    (hw : Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase (φ-(-a))))) :
    let f := rootBranch k m P ξ θ a A D C
    let g := rootBranch k m P ξ φ (-a) B' D C
    ∀ᶠ i in l, (f (u i)-g (u i)).im < (A 0-B' 0).im ∧
      (u i * (deriv f (u i)-deriv g (u i))).im < 0 := by
  obtain ⟨h₁,h₂⟩ := hx.branch_limit hA hk hm hm' hp hb hv
  obtain ⟨h₃,h₄⟩ := hx.branch_limit hB hk hm hm' hp hb hw
  have h₅ := h₁.sub h₃
  have h₆ := h₂.sub h₄
  simp only [← sub_div,← mul_sub] at h₅ h₆
  have hs := heightScale_pos k m hp hb
  have hc := angular_lower hk hm ha ha'
  have hd : ((collisionExponent k m:ℂ)*(angularTerm k m a - angularTerm k m (-a))).im < 0 := by
    rw [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
    exact mul_neg_of_pos_of_neg (collisionExponent_pos hk hm) hc
  dsimp only
  filter_upwards [im_sign_of_scale h₅ hc hs,im_sign_of_scale h₆ hd hs] with i hi hj
  refine ⟨?_,hj⟩
  simp only [Complex.sub_im] at hi ⊢
  linarith

end HeunSpectralTrees.Geometry
