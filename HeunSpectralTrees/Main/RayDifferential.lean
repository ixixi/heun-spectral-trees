module

public import HeunSpectralTrees.Geometry.Ratio
public import HeunSpectralTrees.Geometry.Separation
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A rational differential for the energy computation -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy

open Geometry Polynomial Filter Topology

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {γ : ℝ → ℂ} {s : ℝ}

/-- Logarithmic derivative of the metric differential on a regular chart. -/
def connection (k : ℕ) (Q : ℂ[X]) (t z : ℂ) : ℂ :=
  (1/(z-t) - Q.derivative.eval z / Q.eval z) / (k:ℂ)

theorem reciprocal_velocity (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hγ : IsShortestRay k Q t γ) (hs : 0 < s) :
    HasDerivAt (fun u => (deriv γ u)⁻¹) (connection k Q t (γ s)) s := by
  have h₁ := hγ.ratio_deriv hk hd hQ hm hs
  have h₂ := (hγ.differentiableAt hk hd hm hs).hasDerivAt.sub_const t
  have hz := sub_ne_zero.mpr (hγ.regular hk hd hm hs).1
  have hv := hγ.velocity_ne_zero hk hd hQ hm hs
  have h := h₁.fun_div h₂ hz
  have hk' : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hq := (hγ.regular hk hd hm hs).2
  have he : deriv (fun z => Q.eval z) (γ s) = Q.derivative.eval (γ s) :=
    by rw [Polynomial.deriv]
  rw [he] at h
  refine (show HasDerivAt (fun u => departureRatio t γ u / (γ u-t))
      (connection k Q t (γ s)) s from ?_).congr_of_eventuallyEq ?_
  · convert h using 1
    unfold connection departureRatio
    field_simp
    ring
  · filter_upwards [lt_mem_nhds hs] with u hu
    have hu' := sub_ne_zero.mpr (hγ.regular hk hd hm hu).1
    unfold departureRatio
    rw [div_right_comm,div_self hu',one_div]

theorem pole_transport (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hγ : IsShortestRay k Q t γ)
    (hs : 0 < s) (hz : z ≠ γ s) :
    HasDerivAt (fun u => (deriv γ u)⁻¹ / (z-γ u))
      (connection k Q t (γ s)/(z-γ s) + 1/(z-γ s)^2) s := by
  have h₁ := reciprocal_velocity hk hd hQ hm hγ hs
  have h₂ := (hγ.differentiableAt hk hd hm hs).hasDerivAt.const_sub z
  have hv := hγ.velocity_ne_zero hk hd hQ hm hs
  have hz' := sub_ne_zero.mpr hz
  convert h₁.fun_div h₂ hz' using 1
  field_simp
  ring

theorem connection_labels (k : ℕ)
    (t : ℂ) (hz : Q.eval z ≠ 0) :
    connection k Q t z = (1/(z-t) -
      ((Q.roots.map (fun ξ => 1/(z-ξ))).sum)) / (k:ℂ) := by
  rw [connection,(IsAlgClosed.splits _).eval_derivative_div_eval_of_ne_zero hz]

end HeunSpectralTrees.Energy
