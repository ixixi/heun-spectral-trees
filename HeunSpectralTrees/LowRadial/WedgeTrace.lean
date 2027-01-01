module

public import HeunSpectralTrees.LowRadial.CrossingNormal
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-! # One-sided traces via the inverse analytic chart -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology HeunSpectralTrees.LowContact.Hull
noncomputable section

variable {t C : ℝ} {T d p : ℂ} {F U : ℂ → ℂ} {γ : ℝ → ℂ}

structure WedgeTrace (T : ℂ) (C : ℝ) (F : ℂ → ℂ) (γ : ℝ → ℂ) (t : ℝ)
    (U : ℂ → ℂ) : Prop where
  height : T.im ≠ 0
  regular : AnalyticAt ℂ U ((t:ℂ)*T)
  nonzero : deriv U ((t:ℂ)*T) ≠ 0
  edge : ∀ᶠ s : ℝ in 𝓝 t, U ((s:ℂ)*T) = γ s
  interior : ∀ᶠ w in 𝓝 ((t:ℂ)*T), w ∈ W T → F (U w) = C / deriv U w

theorem WedgeTrace.smooth (h : WedgeTrace T C F γ t U) :
    AnalyticAt ℝ γ t ∧ deriv γ t = deriv U ((t:ℂ)*T)*T ∧ deriv γ t ≠ 0 := by
  have hr : AnalyticAt ℝ U ((t:ℂ)*T) := h.regular.restrictScalars
  have ha : AnalyticAt ℝ (fun s : ℝ => U ((s:ℂ)*T)) t :=
    hr.comp (f := fun s : ℝ => (s:ℂ)*T) ((ofRealCLM.analyticAt t).mul analyticAt_const)
  have hd : HasDerivAt (fun s : ℂ => U (s*T)) (deriv U ((t:ℂ)*T)*T) (t:ℂ) := by
    simpa [Function.comp_def] using
      h.regular.differentiableAt.hasDerivAt.comp (t:ℂ) ((hasDerivAt_id' (t:ℂ)).mul_const T)
  have hh : (fun s : ℝ => U ((s:ℂ)*T)) =ᶠ[𝓝 t] γ := h.edge
  have hd' := (hd.comp_ofReal.congr_of_eventuallyEq hh.symm).deriv
  exact ⟨ha.congr h.edge,hd',hd'.symm ▸ mul_ne_zero h.nonzero
    (show T ≠ 0 from fun e => h.height (by rw [e];rfl))⟩

theorem WedgeTrace.approach (h : WedgeTrace T C F γ t U) (ht : t ∈ Ioo (0:ℝ) 1)
    (hs : (d/deriv γ t).im*T.im < 0) :
    Tendsto (fun ε : ℝ => F (γ t + ε • d)) (𝓝[>] 0) (𝓝 (C*T / deriv γ t)) := by
  let a := (t:ℂ)*T
  let L := h.regular.hasStrictDerivAt.localInverse _ _ _ h.nonzero
  have he : U a = γ t := h.edge.self_of_nhds
  have h0 : L (γ t) = a := by rw [← he];exact HasStrictFDerivAt.localInverse_apply_image ..
  have hd : HasDerivAt L (deriv U a)⁻¹ (γ t) := by
    rw [← he]
    exact (h.regular.hasStrictDerivAt.to_localInverse h.nonzero).hasDerivAt
  have hr : ∀ᶠ z in 𝓝 (γ t), U (L z) = z := by
    rw [← he]
    exact h.regular.hasStrictDerivAt.eventually_right_inverse h.nonzero
  have hl : HasDerivAt (fun ε : ℝ => L (γ t + ε • d)) ((deriv U a)⁻¹*d) 0 := by
    have hc : HasDerivAt (fun z : ℂ => γ t + z*d) d ((0:ℝ):ℂ) := by
      simpa using (((hasDerivAt_id' ((0:ℝ):ℂ)).mul_const d).const_add (γ t))
    have hi : HasDerivAt L (deriv U a)⁻¹ (γ t + ((0:ℝ):ℂ)*d) := by simpa using hd
    simpa [Function.comp_def,real_smul] using (hi.comp (h := fun z : ℂ => γ t + z*d) ((0:ℝ):ℂ) hc).comp_ofReal
  have hw := enter_region h.height ht (L := fun ε => L (γ t + ε • d))
    (by simpa using h0) hl (by
      rw [h.smooth.2.1,div_mul_eq_div_div,div_eq_mul_inv d,mul_comm d] at hs
      exact hs)
  have ht' : Tendsto (fun ε : ℝ => L (γ t + ε • d)) (𝓝[>] 0) (𝓝 a) := by
    simpa [h0] using (hl.continuousAt.continuousWithinAt (s := Ioi 0)).tendsto
  have hd' := h.regular.deriv.continuousAt.tendsto.comp ht'
  have hp : Tendsto (fun ε : ℝ => γ t + ε • d) (𝓝[>] 0) (𝓝 (γ t)) := by
    simpa using ((show ContinuousAt (fun ε : ℝ => γ t + ε • d) 0 by fun_prop).continuousWithinAt
      (s := Ioi 0)).tendsto
  have ht0 : T ≠ 0 := fun e => h.height (by rw [e];rfl)
  rw [h.smooth.2.1,mul_div_mul_right _ _ ht0]
  refine (tendsto_const_nhds.div hd' h.nonzero).congr' ?_
  filter_upwards [ht'.eventually h.interior,hw,hp.eventually hr] with ε h₁ h₂ h₃
  exact (h₁ h₂).symm.trans (congrArg F h₃)

end
end HeunSpectralTrees.LowRadial
