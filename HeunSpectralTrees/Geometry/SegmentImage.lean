module

public import HeunSpectralTrees.Geometry.PlaneStraight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The image of a geodesic in a single flat coordinate -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {D s : ℝ} {f : ℝ → ℂ}

theorem local_affine_derivative {v : ℂ}
    (h : ∀ᶠ t in 𝓝 s, f t - f s = ((t-s:ℝ):ℂ)*v) :
    ∀ᶠ r in 𝓝 s, HasDerivAt f v r := by
  filter_upwards [eventually_eventually_nhds.mpr h] with r hr
  have h₁ : HasDerivAt (fun t : ℝ => ((t-s:ℝ):ℂ)*v + f s) v r := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using!
      ((((hasDerivAt_id' r).sub_const s).ofReal_comp.mul_const v).add_const (f s))
  exact h₁.congr_of_eventuallyEq (hr.mono fun _ ht => sub_eq_iff_eq_add.mp ht)

theorem straight_image {U : Set ℝ} (hU : IsOpen U) (hcon : IsPreconnected U)
    (h₀ : U ∈ 𝓝[>] (0:ℝ)) (ht : Tendsto f (𝓝[>] 0) (𝓝 0))
    (h : ∀ s ∈ U, ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ᶠ r in 𝓝 s,
      f r - f s = ((r-s:ℝ):ℂ)*v) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ r ∈ U, f r = (r:ℂ)*v := by
  have h₁ (r : ℝ) (hr : r ∈ U) : HasDerivAt (deriv f) 0 r := by
    obtain ⟨v,_,hv⟩ := h r hr
    apply (hasDerivAt_const r v).congr_of_eventuallyEq
    exact (local_affine_derivative hv).mono fun _ hx => hx.deriv
  have h₂ (s t : ℝ) (hs : s ∈ U) (ht : t ∈ U) : deriv f s = deriv f t :=
    hU.is_const_of_deriv_eq_zero hcon
      (show DifferentiableOn ℝ (deriv f) U from fun x hx =>
        (h₁ x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (h₁ x hx).deriv) hs ht
  obtain ⟨s,hs⟩ := Filter.nonempty_of_mem h₀
  obtain ⟨v,hv,he⟩ := h s hs
  have h₃ := (local_affine_derivative he).self_of_nhds.deriv
  let g := fun r : ℝ => f r - (r:ℂ)*v
  have h₄ (r : ℝ) (hr : r ∈ U) : HasDerivAt g 0 r := by
    obtain ⟨w,_,hw⟩ := h r hr
    have hf := (local_affine_derivative hw).self_of_nhds
    have he' := (hf.deriv.symm.trans (h₂ r s hr hs)).trans h₃
    have hlin : HasDerivAt (fun t : ℝ => (t:ℂ)*v) v r := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using!
        (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const v
    rw [he'] at hf
    simpa only [sub_self] using! hf.fun_sub hlin
  have hg : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero,zero_mul,sub_zero] using!
      ht.sub (((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const v)
  refine ⟨v,hv,fun r hr => sub_eq_zero.mp ?_⟩
  change g r = 0
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hg
  filter_upwards [h₀] with t ht'
  exact hU.is_const_of_deriv_eq_zero hcon
    (show DifferentiableOn ℝ g U from fun x hx => (h₄ x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h₄ x hx).deriv) hr ht'

theorem segment_image (hD : 0 < D) (h₀ : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hD' : ContinuousAt f D)
    (h : ∀ s ∈ Ioo 0 D, ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ᶠ r in 𝓝 s,
      f r - f s = ((r-s:ℝ):ℂ)*v) : ‖f D‖ = D := by
  obtain ⟨v,hv,h₁⟩ := straight_image isOpen_Ioo isPreconnected_Ioo
    (Ioo_mem_nhdsGT hD) h₀ h
  have he : f D = (D:ℂ)*v := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (hD'.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio D)))
      (((Complex.continuous_ofReal.tendsto D).mono_left nhdsWithin_le_nhds).mul_const v)
    filter_upwards [Ioo_mem_nhdsLT hD] with t ht using h₁ t ht
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD,hv,mul_one]

end HeunSpectralTrees.Geometry
