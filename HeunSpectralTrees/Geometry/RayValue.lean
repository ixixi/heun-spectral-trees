module

public import HeunSpectralTrees.Geometry.UniformEscape
public import HeunSpectralTrees.Geometry.AsymptoticHeight
import Mathlib.Tactic.Linarith

/-! # Equality in the end comparison for a minimizing ray -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ : ℝ → ℂ} {r R ρ s : ℝ}
    {P G : ℂ → ℂ}

theorem EndPatch.ray_terminal (h : EndPatch k Q t P G r ρ) (hr : 0 < r)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hγ : IsShortestRay k Q t γ) (hR : 0 < R)
    (hout : ∀ s > R, γ s ≠ 0 ∧ (γ s)⁻¹ ∈ ball (0:ℂ) r) (hs : R < s) :
    (Real.exp s:ℂ) * endMap P (γ s)⁻¹ = (terminalCoefficient γ)⁻¹ := by
  let f := fun u : ℝ => (Real.exp u:ℂ) * endMap P (γ u)⁻¹
  have hP := fun (w : ℂ) (hw : w ∈ ball (0:ℂ) r) => endMap_deriv hQ (h.2.2.1 w hw).2.1
  have hv := h.ray_velocity hk hd hQ hm hγ hR hout
  have hF (u : ℝ) (hu : u ∈ Ioi R) : HasDerivAt f 0 u :=
    endMap_along_ray (hγ.differentiableAt hk hd hm (hR.trans hu)) (hv _ hu)
      (hout _ hu).1 (hP _ (hout _ hu).2)
  obtain ⟨hn,_,he⟩ := hγ.terminal_formula hk hd hQ hm (ball_mem_nhds _ hr) h.1
    (h.2.2.1 _ (mem_ball_self hr)).1 hP
  obtain ⟨u,hu,he'⟩ := ((eventually_gt_atTop R).and he).exists
  have hh := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (show DifferentiableOn ℝ f (Ioi R) from fun a ha =>
      (hF a ha).differentiableAt.differentiableWithinAt)
    (fun a ha => (hF a ha).deriv) hs hu
  exact hh.trans he'

theorem EndPatch.ray_value (h : EndPatch k Q t P G r ρ) (hr : 0 < r)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hγ : IsShortestRay k Q t γ) (hR : 0 < R)
    (hout : ∀ s > R, γ s ≠ 0 ∧ (γ s)⁻¹ ∈ ball (0:ℂ) r) (hs : R < s) :
    -Real.log ‖endMap P (γ s)⁻¹‖ - s = metricHeight k Q t := by
  have hlog := congrArg (fun x : ℂ => Real.log ‖x‖)
    (h.ray_terminal hr hk hd hQ hm hγ hR hout hs)
  have hw : endMap P (γ s)⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero (hout s hs).1) (Complex.exp_ne_zero _)
  change Real.log ‖(Real.exp s:ℂ)*endMap P (γ s)⁻¹‖ =
    Real.log ‖(terminalCoefficient γ)⁻¹‖ at hlog
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_inv,
    Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hw),hγ.terminal_norm hk hd hQ hm,
    Real.log_inv,Real.log_exp,Real.log_exp] at hlog
  linarith

theorem logarithm_at {a : ℂ} (ha : a ≠ 0) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L a ∧ HasDerivAt L a⁻¹ a ∧
      ∀ᶠ z in 𝓝 a, (L z).re = Real.log ‖z‖ ∧ Complex.exp (L z) = z := by
  let L := fun z : ℂ => Complex.log (z/a) + Complex.log a
  have h : a/a ∈ Complex.slitPlane := by rw [div_self ha]; exact Complex.one_mem_slitPlane
  have hd := ((Complex.hasDerivAt_log h).comp (h := fun z : ℂ => z/a) a ((hasDerivAt_id' a).div_const a)).add_const
    (Complex.log a)
  rw [div_self ha,inv_one,one_mul,one_div] at hd
  refine ⟨L,((analyticAt_id.div analyticAt_const ha).clog h).add analyticAt_const,hd,?_⟩
  filter_upwards [continuousAt_id.eventually_ne ha] with z hz
  change z ≠ 0 at hz
  unfold L
  constructor
  · rw [Complex.add_re,Complex.log_re,Complex.log_re,norm_div,
      Real.log_div (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr ha),sub_add_cancel]
  · rw [Complex.exp_add,Complex.exp_log (div_ne_zero hz ha),Complex.exp_log ha,div_mul_cancel₀ _ ha]

end HeunSpectralTrees.Geometry
