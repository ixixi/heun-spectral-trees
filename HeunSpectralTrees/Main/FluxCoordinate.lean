module

public import HeunSpectralTrees.Main.FluxContinue
import Mathlib.Tactic.Ring

/-! # Differentiating the oriented real coordinate on a moving arc -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Periods Complex Filter Set Transfer Selection Polynomial
open scoped Topology Real
variable {k : ℕ} {Q : ℂ[X]} {z : ℝ → ℂ} {u : ℝ} {A B : ℂ → ℂ} {t : ℂ}
    {γ δ : ℝ → ℝ → ℂ}

def arcParameter (A B : ℂ → ℂ) (t : ℂ) (z : ℝ → ℂ) (x : ℝ) : ℝ :=
  (actionChart A B t (z x)).im

theorem arcParameter_deriv (ha : AnalyticAt ℂ A (z u)) (hb : AnalyticAt ℂ B (z u))
    (hz : AnalyticAt ℝ z u) (t : ℂ) :
    HasDerivAt (arcParameter A B t z)
      (((deriv A (z u)-deriv B (z u))*deriv z u).im) u := by
  have hd := ((ha.differentiableAt.hasDerivAt.fun_sub hb.differentiableAt.hasDerivAt).sub_const
    (A t-B t)).comp u hz.differentiableAt.hasDerivAt
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hd

theorem arcParameter_analytic (ha : AnalyticAt ℂ A (z u)) (hb : AnalyticAt ℂ B (z u))
    (hz : AnalyticAt ℝ z u) (t : ℂ) : AnalyticAt ℝ (arcParameter A B t z) u := by
  have h : AnalyticAt ℂ (actionChart A B t) (z u) := (ha.sub hb).sub analyticAt_const
  exact (imCLM.analyticAt _).comp (f := actionChart A B t ∘ z)
    ((h.restrictScalars (𝕜 := ℝ)).comp hz)

theorem arcParameter_pos (hz : AnalyticAt ℝ z u)
    (hp : OrientedPair k Q (z u) (deriv z u) (γ u) (δ u))
    (hb : TwoBranches k Q (z u) (γ u) (δ u) A B) :
    0 < deriv (arcParameter A B (z u) z) u := by
  rw [(arcParameter_deriv hb.left hb.right hz _).deriv,
    hb.variation₁.deriv,hb.variation₂.deriv]
  have h' := neg_pos.mpr hp.negative
  rw [← neg_im] at h'
  convert h' using 2
  rw [div_eq_mul_inv]
  ring

theorem oriented_coordinate (hz : AnalyticAt ℝ z u)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k)
    (hp : ∀ᶠ x in 𝓝 u, OrientedPair k Q (z x) (deriv z x) (γ x) (δ x)) :
    ∃ A B, TwoBranches k Q (z u) (γ u) (δ u) A B ∧
      ∀ᶠ x in 𝓝 u, ContinuousAt (arcParameter A B (z u) z) x ∧
        0 < deriv (arcParameter A B (z u) z) x ∧
        (actionChart A B (z u) (z x)).re = 0 ∧
        rayGap (γ x) (δ x) = rayGap (γ u) (δ u) - arcParameter A B (z u) z x/(2*π) := by
  have h := hp.self_of_nhds
  obtain ⟨A,B,hb,he⟩ := h.continued hk hd hQ hm
  let f := arcParameter A B (z u) z
  have hf := arcParameter_analytic hb.left hb.right hz (z u)
  have hpos := hf.deriv.continuousAt.eventually (lt_mem_nhds (arcParameter_pos hz h hb))
  have hu : f u = 0 := by simp [f,arcParameter,actionChart]
  have hg : ∀ᶠ x in 𝓝 u, rayGap (γ u) (δ u) - f x/(2*π) ∈ Ioo (0:ℝ) 1 :=
    (continuousAt_const.sub (hf.continuousAt.div_const _)).eventually
      (isOpen_Ioo.mem_nhds (by change rayGap (γ u) (δ u) - f u/(2*π) ∈ Ioo (0:ℝ) 1; simpa only [hu,zero_div, sub_zero] using (h.gap hk hd hQ hm).1))
  refine ⟨A,B,hb,?_⟩
  filter_upwards [hp,hpos,hg,hz.continuousAt.eventually he,hz.eventually_analyticAt,
      hz.continuousAt.eventually hb.tie,hz.continuousAt.eventually hb.left.eventually_analyticAt,
      hz.continuousAt.eventually hb.right.eventually_analyticAt]
    with x hx h₁ h₂ hw ht he' ha hb'
  have hi : 0 < ((deriv A (z x)-deriv B (z x))*deriv z x).im := by
    rw [← (arcParameter_deriv ha hb' ht (z u)).deriv]
    exact h₁
  have hh := hw _ _ _ hx hi
  refine ⟨(arcParameter_analytic ha hb' ht _).continuousAt,h₁,?_,
    gap_change h hx hk hd hQ hm hb.phase₁ hb.phase₂ hh.1 hh.2 h₂⟩
  have eq := he'.mp ⟨_,_,hx.left,hx.right,hx.ne⟩
  simp [actionChart,hb.equal,eq]

end HeunSpectralTrees.Planar
