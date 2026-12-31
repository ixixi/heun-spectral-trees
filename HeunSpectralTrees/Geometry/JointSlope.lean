module

public import HeunSpectralTrees.Geometry.JointCone
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! # Joint analyticity of the regular part of a logarithmic differential -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ → ℂ} {p : E}

theorem vertical_analytic {q : E × ℂ} (hf : AnalyticAt ℂ F q) :
    AnalyticAt ℂ (fun u : E × ℂ => deriv (fun z => F (u.1,z)) u.2) q := by
  let L := ContinuousLinearMap.apply ℂ ℂ ((0:E),(1:ℂ))
  refine ((L.analyticAt _).comp hf.fderiv).congr ?_
  filter_upwards [hf.eventually_analyticAt] with u hu
  have h : HasDerivAt (fun z => (u.1,z)) (0,1) u.2 :=
    (hasDerivAt_const u.2 u.1).prodMk (hasDerivAt_id' u.2)
  exact (hu.differentiableAt.hasFDerivAt.comp_hasDerivAt u.2 h).deriv.symm

theorem joint_dslope_analytic (hf : AnalyticAt ℂ F (p,0)) :
    AnalyticAt ℂ (fun q : E × ℂ => dslope (fun z => F (q.1,z)) 0 q.2) (p,0) := by
  obtain ⟨H,hH,he⟩ := powerMean_chart (vertical_analytic hf) (b := 0) le_rfl
  simp only [Complex.ofReal_zero,zero_add,one_mul] at he
  have hv := he.and (hf.eventually_analyticAt.and hH.eventually_analyticAt)
  rw [nhds_prod_eq] at hv
  obtain ⟨U,hU,V,hV,h⟩ := eventually_prod_iff.mp hv
  obtain ⟨r,hr,hr'⟩ := eventually_nhds_iff_ball.mp hV
  apply hH.congr
  rw [nhds_prod_eq]
  refine eventually_prod_iff.mpr ⟨U,hU,fun z => z ∈ ball (0:ℂ) r,ball_mem_nhds _ hr,?_⟩
  intro u hu z hz
  let f := fun x : ℂ => x * H (u,x) - F (u,x)
  have hd : ∀ x ∈ ball (0:ℂ) r, HasDerivAt f 0 x := by
    intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := h hu (hr' x hx)
    have hh := ((hasDerivAt_id' x).mul (analytic_at_slice h₃).differentiableAt.hasDerivAt).sub
      (analytic_at_slice h₂).differentiableAt.hasDerivAt
    rw [one_mul,h₁,sub_self] at hh
    exact hh
  by_cases hz' : z = 0
  · subst z
    have hh := (h hu (hr' 0 hz)).1
    simp only [zero_mul,add_zero] at hh
    simpa only [dslope_same] using hh
  · have hh := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 r).isPreconnected
      (show DifferentiableOn ℂ f (ball 0 r) from fun x hx =>
        (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hz (mem_ball_self hr)
    change H (u,z) = dslope (fun x => F (u,x)) 0 z
    rw [dslope_of_ne _ hz',slope_def_field,sub_zero,eq_div_iff hz',mul_comm]
    unfold f at hh
    rw [zero_mul,zero_sub] at hh
    exact (sub_eq_iff_eq_add.mp hh).trans (by ring)

end HeunSpectralTrees.Geometry
