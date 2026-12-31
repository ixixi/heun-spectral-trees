module

public import HeunSpectralTrees.Geometry.JointCone
public import HeunSpectralTrees.Geometry.ConeModel
public import HeunSpectralTrees.Geometry.Ratio
import Mathlib.Tactic.Ring

/-! # The image of a minimizing initial segment in a cone chart -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Set Filter Polynomial
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ : ℝ → ℂ} {U : ℂ → ℂ} {τ s : ℝ}

theorem IsShortestRay.cone_power (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hτ : 0 < τ) (h₀ : U t = 0) (hU : ∀ s ∈ Icc 0 τ, AnalyticAt ℂ U (γ s))
    (he : ∀ s ∈ Ioo 0 τ, (coneExponent k:ℂ)^k * U (γ s) * deriv U (γ s)^k =
      (γ s-t)/Q.eval (γ s)) (hs : s ∈ Ioo 0 τ) :
    U (γ s) ^ (k+1) = (s:ℂ)^k := by
  have hd' (x : ℝ) (hx : x ∈ Ioo 0 τ) : HasDerivAt (U ∘ γ) (deriv U (γ x) * deriv γ x) x :=
    (hU x (Ioo_subset_Icc_self hx)).differentiableAt.hasDerivAt.comp x
      (hγ.differentiableAt hk hd hm hx.1).hasDerivAt
  refine model_power (u := U ∘ γ) hk hτ ?_ ?_ ?_ hs
  · have hu := hU 0 (left_mem_Icc.mpr hτ.le)
    rw [hγ.1 0 le_rfl] at hu
    exact h₀ ▸ hu.continuousAt.tendsto.comp hγ.tendsto_start
  · intro r hr
    refine ⟨(hd' r hr).differentiableAt,?_⟩
    have h₁ : DifferentiableAt ℝ (fun x => deriv U (γ x)) r :=
      ((hU r (Ioo_subset_Icc_self hr)).deriv.differentiableAt.hasDerivAt.comp r
        (hγ.differentiableAt hk hd hm hr.1).hasDerivAt).differentiableAt
    apply (h₁.mul (hγ.acceleration hk hd hm hr.1)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    exact (hd' x hx).deriv
  · intro r hr
    rw [(hd' r hr).deriv,Function.comp_apply,mul_pow,← mul_assoc,he r hr,div_mul_eq_mul_div,
      hγ.arclength hk hd hQ hm hr.1,div_self (hγ.regular hk hd hm hr.1).2]

theorem inverse_cone_equation {G : ℂ → ℂ} {x : ℂ} (hU : AnalyticAt ℂ U (G x))
    (hG : AnalyticAt ℂ G x) (h : ∀ᶠ y in 𝓝 x, U (G y) = y)
    (he : (coneExponent k:ℂ)^k * U (G x) * deriv U (G x)^k = (G x-t) / Q.eval (G x)) :
    ((G x-t) / Q.eval (G x)) * deriv G x ^ k = (coneExponent k:ℂ)^k * x := by
  have hh : deriv U (G x) * deriv G x = 1 :=
    (hU.differentiableAt.hasDerivAt.comp x hG.differentiableAt.hasDerivAt).unique
      ((hasDerivAt_id' x).congr_of_eventuallyEq h)
  rw [← he,mul_assoc,← mul_pow,hh,one_pow,mul_one,h.self_of_nhds]

end HeunSpectralTrees.Geometry
