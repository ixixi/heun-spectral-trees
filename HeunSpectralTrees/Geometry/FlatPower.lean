module

public import HeunSpectralTrees.Geometry.JointRegular
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The time increment in a flat chart lies in a discrete set -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ : ℝ → ℂ} {s r x y : ℝ} {U : ℂ → ℂ}

theorem IsShortestRay.flat_power (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k)
    (hu : ∀ a ∈ ball s r, 0 < a ∧ AnalyticAt ℂ U (γ a) ∧
      deriv U (γ a)^k = (γ a-t)/Q.eval (γ a))
    (hx : x ∈ ball s r) (hy : y ∈ ball s r) :
    (U (γ y)-U (γ x))^k = ((y-x:ℝ):ℂ)^k := by
  let v := fun a => deriv U (γ a) * deriv γ a
  have hc : ContinuousOn v (ball s r) := by
    intro a ha
    exact (((hu a ha).2.1.deriv.continuousAt.comp'
      (f := γ) hγ.2.1.continuousAt).mul
      (hγ.acceleration hk hd hm (hu a ha).1).continuousAt).continuousWithinAt
  have he : ∀ a ∈ ball s r, v a ^ k = 1 := by
    intro a ha
    unfold v
    rw [mul_pow,(hu a ha).2.2,div_mul_eq_mul_div,hγ.arclength hk hd hQ hm (hu a ha).1,
      div_self (hγ.regular hk hd hm (hu a ha).1).2]
  have hf : (v '' ball s r).Finite := by
    apply (nthRootsFinset k (1:ℂ)).finite_toSet.subset
    rintro _ ⟨a,ha,rfl⟩
    exact (mem_nthRootsFinset hk _).mpr (he a ha)
  have hs : (v '' ball s r).Subsingleton := Set.not_nontrivial_iff.mp fun hn =>
    ((convex_ball s r).isPreconnected.image v hc).infinite_of_nontrivial hn hf
  let f := fun a : ℝ => U (γ a) - (a:ℂ) * v x
  have h (a : ℝ) (ha : a ∈ ball s r) : HasDerivAt f 0 a := by
    have h₁ : HasDerivAt (U ∘ γ) (v a) a :=
      (hu a ha).2.1.differentiableAt.hasDerivAt.comp a
        (hγ.differentiableAt hk hd hm (hu a ha).1).hasDerivAt
    have h₂ : HasDerivAt (fun b : ℝ => (b:ℂ) * v x) (v x) a := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
        (Complex.ofRealCLM.hasDerivAt (x := a)).mul_const (v x)
    rw [hs (mem_image_of_mem v ha) (mem_image_of_mem v hx)] at h₁
    have hh := h₁.sub h₂
    rw [sub_self] at hh
    exact hh
  have hh := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s r).isPreconnected
    (show DifferentiableOn ℝ f (ball s r) from fun a ha =>
      (h a ha).differentiableAt.differentiableWithinAt)
    (fun a ha => (h a ha).deriv) hy hx
  have hh' : U (γ y)-U (γ x) = ((y-x:ℝ):ℂ) * v x := by
    rw [Complex.ofReal_sub,sub_mul]
    unfold f at hh
    linear_combination hh
  rw [hh',mul_pow,he x hx,mul_one]

end HeunSpectralTrees.Geometry
