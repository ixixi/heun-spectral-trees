module

public import HeunSpectralTrees.Geometry.PlaneStraight
public import HeunSpectralTrees.Geometry.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transport for an arbitrary constant phase -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial MeasureTheory Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ}
variable {t : ℂ} {γ : ℝ → ℂ} {s : ℝ}

theorem IsGeodesicRay.local_phase (hγ : IsGeodesicRay k Q t γ)
    (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ᶠ u in 𝓝 s,
      DifferentiableAt ℝ γ u ∧ rayPhase k Q t γ u = v ^ k := by
  obtain ⟨ht,hq⟩ := hγ.regular hk hQ hm hs
  obtain ⟨P,_,hP⟩ := regular_coordinate hk ht hq
  have hflat := hP.mono (fun _ h => h.1)
  obtain ⟨v,hv,hline⟩ := hγ.local_line hk hQ hm hs hflat
  refine ⟨v,hv,?_⟩
  filter_upwards [line_velocity hγ.2.1 hflat hline,
    hγ.2.1.continuousAt.eventually hP] with u hu hu'
  exact ⟨hu.1,by rw [rayPhase,← hu'.2,← mul_pow,hu.2]⟩

theorem IsGeodesicRay.differentiableAt (hγ : IsGeodesicRay k Q t γ)
    (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s) :
    DifferentiableAt ℝ γ s := by
  obtain ⟨_,_,h⟩ := hγ.local_phase hk hQ hm hs
  exact h.self_of_nhds.1

theorem IsGeodesicRay.acceleration (hγ : IsGeodesicRay k Q t γ)
    (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s) :
    DifferentiableAt ℝ (deriv γ) s := by
  obtain ⟨ht,hq⟩ := hγ.regular hk hQ hm hs
  obtain ⟨P,_,hP⟩ := regular_coordinate hk ht hq
  have hflat := hP.mono (fun _ h => h.1)
  obtain ⟨v,hv,hline⟩ := hγ.local_line hk hQ hm hs hflat
  have hvel := line_velocity hγ.2.1 hflat hline
  have ha : AnalyticAt ℂ P (γ s) := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hflat.mono fun _ hx => by obtain ⟨_,_,d,hd,_⟩ := hx; exact hd.differentiableAt)
  have hdP : DifferentiableAt ℝ (fun u => deriv P (γ u)) s :=
    (ha.deriv.differentiableAt.hasDerivAt.comp s
      (hγ.differentiableAt hk hQ hm hs).hasDerivAt).differentiableAt
  have hv₀ : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  have hn : deriv P (γ s) ≠ 0 := left_ne_zero_of_mul
    (hvel.self_of_nhds.2.trans_ne hv₀)
  apply ((differentiableAt_const v).div hdP hn).congr_of_eventuallyEq
  filter_upwards [hvel] with u hu
  exact (eq_div_iff (left_ne_zero_of_mul (hu.2.trans_ne hv₀))).mpr
    ((mul_comm _ _).trans hu.2)

theorem IsGeodesicRay.constant_phase (hγ : IsGeodesicRay k Q t γ)
    (hk : 0 < k) (hQ : Q ≠ 0) (hm : ∀ z, Q.rootMultiplicity z < k) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ s > 0, (γ s-t)*deriv γ s ^ k = Q.eval (γ s)*c := by
  obtain ⟨v,hv,hv'⟩ := hγ.local_phase hk hQ hm zero_lt_one
  have h (u : ℝ) (hu : 0 < u) : HasDerivAt (rayPhase k Q t γ) 0 u := by
    obtain ⟨w,_,hw⟩ := hγ.local_phase hk hQ hm hu
    exact (hasDerivAt_const u (w ^ k)).congr_of_eventuallyEq (hw.mono fun _ h => h.2)
  refine ⟨v^k,by rw [norm_pow,hv,one_pow],?_⟩
  intro r hr
  have he := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (show DifferentiableOn ℝ (rayPhase k Q t γ) (Ioi 0) from fun x hx =>
      (h x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h x hx).deriv) hr zero_lt_one
  have h₁ := he.trans hv'.self_of_nhds.2
  rw [rayPhase,div_mul_eq_mul_div,div_eq_iff (hγ.regular hk hQ hm hr).2] at h₁
  exact h₁.trans (mul_comm _ _)

theorem IsGeodesicRay.velocity_ne_zero (hγ : IsGeodesicRay k Q t γ)
    (hk : 0 < k) (hQ : Q ≠ 0) (hm : ∀ z, Q.rootMultiplicity z < k) (hs : 0 < s) :
    deriv γ s ≠ 0 := by
  obtain ⟨c,hc,h⟩ := hγ.constant_phase hk hQ hm
  have h₁ := (h s hs).trans_ne (mul_ne_zero (hγ.regular hk hQ hm hs).2
    (norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero)))
  intro h'
  rw [h',zero_pow hk.ne',mul_zero] at h₁
  exact h₁ rfl

theorem IsGeodesicRay.ratio_deriv (hγ : IsGeodesicRay k Q t γ)
    (hk : 0 < k) (hQ : Q ≠ 0) (hm : ∀ z, Q.rootMultiplicity z < k) (hs : 0 < s) :
    HasDerivAt (departureRatio t γ)
      (1 + (1-(γ s-t)*deriv (fun z => Q.eval z) (γ s) / Q.eval (γ s)) / (k:ℂ)) s := by
  have hg := (hγ.differentiableAt hk hQ hm hs).hasDerivAt
  have ha := (hγ.acceleration hk hQ hm hs).hasDerivAt
  have hv := hγ.velocity_ne_zero hk hQ hm hs
  have ht := sub_ne_zero.mpr (hγ.regular hk hQ hm hs).1
  obtain ⟨c,hc,h⟩ := hγ.constant_phase hk hQ hm
  have h₁ := (hg.sub_const t).mul (ha.fun_pow k)
  have h₂ := ((Q.differentiable (γ s)).hasDerivAt.mul_const c).comp s hg
  have he := h₁.unique (h₂.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hs] with u hu
    exact h u hu))
  have hd := (hg.sub_const t).fun_div ha hv
  rw [ratio_deriv_formula hk ht hv he,h s hs,← mul_assoc (γ s-t) _ c,
    mul_div_mul_right _ _ (norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero))] at hd
  exact hd

end HeunSpectralTrees.Geometry
