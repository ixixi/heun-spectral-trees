module

public import HeunSpectralTrees.Main.CornerGerm
public import HeunSpectralTrees.Periods.JumpMeasure
import Mathlib.Tactic.Ring

/-! # Parametrizing a half-arc by the imaginary difference of two actions -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Periods Complex Filter Set
open scoped Topology Real

variable {ι : Type*} {t : ℂ} {F : ι → ℂ → ℂ} {i j : ι}

theorem RegularCorner.arc (hr : RegularCorner F t) (hi : i ≠ j) :
    ∃ z : ℝ → ℂ, z 0 = t ∧
      (∀ᶠ u in 𝓝 0, AnalyticAt ℝ z u ∧ actionChart (F i) (F j) t (z u) = (u:ℂ)*I ∧
        (deriv (F i) (z u)-deriv (F j) (z u)) * deriv z u = I) ∧
      ∀ᶠ x in 𝓝 t, OnHalf F t i j x → z (actionChart (F i) (F j) t x).im = x := by
  obtain ⟨w,h₀,hw,h₁,h₂⟩ := regular_action_chart (hr.analytic i) (hr.analytic j)
    (hr.distinct.ne hi)
  have hc : Tendsto w (𝓝 0) (𝓝 t) := h₀ ▸ hw.continuousAt.tendsto
  let f := fun u : ℝ ↦ (u:ℂ)*I
  have h : Tendsto f (𝓝 0) (𝓝 0) := by
    simpa [f] using (show Continuous f by unfold f; fun_prop).tendsto 0
  refine ⟨edgeCurve w, by simp [edgeCurve,h₀],?_,?_⟩
  · filter_upwards [h.eventually hw.eventually_analyticAt,
      h.eventually (eventually_eventually_nhds.mpr h₁),
      (hc.comp h).eventually (hr.analytic i).eventually_analyticAt,
      (hc.comp h).eventually (hr.analytic j).eventually_analyticAt] with u hu he ha hb
    have hf : AnalyticAt ℝ f u := (ofRealCLM.analyticAt u).mul analyticAt_const
    refine ⟨(hu.restrictScalars (𝕜 := ℝ)).comp (f := f) hf,he.self_of_nhds,?_⟩
    have hd := ((ha.differentiableAt.hasDerivAt.fun_sub hb.differentiableAt.hasDerivAt).sub_const
      (F i t-F j t)).comp (f u) hu.differentiableAt.hasDerivAt
    have heq : id =ᶠ[𝓝 (f u)] actionChart (F i) (F j) t ∘ w := EventuallyEq.symm he
    have hq := (hd.congr_of_eventuallyEq heq).deriv
    rw [deriv_id] at hq
    have hfi : HasDerivAt f I u := by simpa [f] using (hasDerivAt_id' u).ofReal_comp.mul_const I
    rw [show deriv (edgeCurve w) u = _ from (hu.differentiableAt.hasDerivAt.comp u hfi).deriv,
      ← mul_assoc]
    exact (congrArg (· * I) hq.symm).trans (one_mul _)
  filter_upwards [h₂] with x hx hox
  unfold edgeCurve
  rw [show ((actionChart (F i) (F j) t x).im:ℂ)*I = actionChart (F i) (F j) t x by
    simpa [hox.1] using re_add_im (actionChart (F i) (F j) t x),hx]

end HeunSpectralTrees.Planar
