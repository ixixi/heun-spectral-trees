module

public import HeunSpectralTrees.Periods.Vertical
public import HeunSpectralTrees.Periods.EdgeSelection

/-! # A real nonzero derivative period on a vertical segment of ties -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ}

theorem vertical_moments (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0)
    (he : ∀ᶠ (x : ℝ) in 𝓝[>] 0, t + I*x ∈ spectralTree k Q) :
    ∃ γ δ, IsShortestRay k Q t γ ∧ IsShortestRay k Q t δ ∧ γ ≠ δ ∧
      (rayMoment γ t - rayMoment δ t).im = 0 := by
  obtain ⟨F,_,h₀,hv,_,_,hi⟩ := fixed_variation hk hd hQ hm ht
  let Y := {γ // IsShortestRay k Q t γ}
  have : Finite Y := (shortestRay_count hk hd hQ hm ht).2.1
  let v := fun x : ℝ => t + I*x
  have h₁ : v 0 = t := by simp [v]
  have h₂ : HasDerivAt v I 0 := by
    simpa only [ofReal_one,mul_one] using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul I).const_add t
  have h₃ : Tendsto v (𝓝[>] 0) (𝓝 t) := h₁ ▸
    h₂.continuousAt.continuousWithinAt (s := Ioi 0)
  have hf : ∀ᶠ (x : ℝ) in 𝓝[>] 0, ∃ i j : Y, i ≠ j ∧ (F i (v x)).re = (F j (v x)).re := by
    filter_upwards [he,h₃.eventually hi,h₃.eventually (tree_near_regular (k := k) ht)] with x hx h h'
    obtain ⟨i,j,hn,hi',hj'⟩ := h.mp (h'.mp hx)
    exact ⟨i,j,hn,hi'.trans hj'.symm⟩
  obtain ⟨i,h⟩ := frequently_exists.mp hf.frequently
  obtain ⟨j,h'⟩ := frequently_exists.mp h
  refine ⟨i.val,j.val,i.property,j.property,fun e => h'.exists.choose_spec.1 (Subtype.ext e),?_⟩
  let d := fun x => (F i (v x)-F j (v x)).re
  have hh : HasDerivAt d ((((k:ℂ)⁻¹ * (rayMoment i.val t - rayMoment j.val t)) * I)).re 0 := by
    rw [mul_sub]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      (((hv i).fun_sub (hv j)).comp_of_eq 0 h₂ h₁.symm)
  have hz : d 0 = 0 := by unfold d; rw [h₁,sub_re,h₀,h₀,sub_self]
  have h₄ : (((k:ℂ)⁻¹ * (rayMoment i.val t - rayMoment j.val t)) * I).re = 0 := by
    by_contra h₅
    obtain ⟨x,⟨_,hx⟩,hx'⟩ := (h'.and_eventually (hh.tendsto_slope_zero_right.eventually_ne h₅)).exists
    have h₆ : d x = 0 := by unfold d; rw [sub_re,hx,sub_self]
    exact hx' (by rw [zero_add,hz,h₆,sub_zero,smul_zero])
  simp only [mul_re,mul_im,I_re,I_im,mul_zero,mul_one,zero_sub,neg_eq_zero,
    inv_im,inv_re,natCast_im,natCast_re,neg_zero,zero_div,zero_mul,add_zero] at h₄
  exact (mul_eq_zero.mp h₄).resolve_left (div_ne_zero (by exact_mod_cast hk.ne')
    (mt normSq_eq_zero.mp (by exact_mod_cast hk.ne')))

end HeunSpectralTrees.Periods
