module

public import HeunSpectralTrees.Main.RayEndpoints
public import HeunSpectralTrees.Selection.RankDerivative
import Mathlib.Tactic.Ring

/-! # The covariant derivative of a ray integral -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Polynomial Filter Topology MeasureTheory Set

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {γ : ℝ → ℂ} {ξ : Fin (k+1) → ℂ}

theorem rayField_eq (γ : ℝ → ℂ) : rayField γ = fun z => -Selection.rayMoment γ z := by
  funext z
  unfold rayField Selection.rayMoment
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [← neg_sub z (γ s), div_neg_eq_neg_div,neg_neg]

theorem field_derivative (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ)) (hz : Q.eval z ≠ 0) (ha : z ∉ range γ) :
    HasDerivAt (rayField γ)
      (connection k Q t z * rayField γ z + rationalPart ξ t (rayField γ) z) z := by
  have ht : z ≠ t := fun h => ha ⟨0, (hγ.1 0 le_rfl).trans h.symm⟩
  have he : ∀ s, z ≠ γ s := fun s h => ha ⟨s,h.symm⟩
  let f := fun s => (deriv γ s)⁻¹ / (z-γ s)
  let r := fun s => rationalPart ξ t (fun w => 1/(w-γ s)) z
  let u := fun s => connection k Q t z * (1/(z-γ s))
  let v := fun s => 1/(γ s-z)^2
  have d : ∀ s : ℝ, 0 < s → HasDerivAt f (r s + u s + v s) s := by
    intro s hs
    have h := (hγ.regular hk hd hm hs)
    dsimp only [r,u,v]
    rw [← divided_connection hξ ht h.1 hz h.2 (he s),← neg_sub z (γ s),neg_sq]
    convert pole_transport hk hd hQ hm hγ hs (he s) using 1
    ring
  have h₀ := (reciprocal_start hγ hk hd hQ hm hq).div (hγ.tendsto_start.const_sub z)
    (sub_ne_zero.mpr ht)
  rw [zero_div] at h₀
  have hend : Tendsto f atTop (𝓝 0) := by
    have h₁ := (reciprocal_end hγ hk hd hQ hm).mul (exponential_ratio z hγ hk hd hQ hm)
    have h₂ := h₁.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
      Real.tendsto_exp_neg_atTop_nhds_zero)
    rw [zero_mul,zero_mul] at h₂
    refine h₂.congr fun s => ?_
    have hn := Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne'
    simp only [f,Function.comp_def,Real.exp_neg,Complex.ofReal_inv,div_eq_mul_inv]
    rw [mul_assoc, mul_right_comm (Real.exp s:ℂ),mul_inv_cancel₀ hn,one_mul]
  obtain ⟨hi,heq⟩ := integrated_rationalPart hγ hk hd hQ hm hq hξ z
  have hj := (rayField_integrable hγ hk hd hQ hm hq (fun s _ => he s)).const_mul
    (connection k Q t z)
  obtain ⟨hv,hdv⟩ := Selection.rayMoment_derivative hγ hk hd hQ hm ha
  have hf := ray_ftc d h₀ hend ((hi.add hj).add hv)
  change (∫ s in Ioi (0:ℝ), r s + u s + v s) = 0 at hf
  have add := integral_add (hi.add hj) hv
  simp only [Pi.add_apply] at add
  unfold r u v at hf
  rw [add,integral_add hi hj] at hf
  rw [heq,integral_const_mul,add_comm (rationalPart ..)] at hf
  have hh : connection k Q t z * rayField γ z + rationalPart ξ t (rayField γ) z =
      -(∫ s in Ioi (0:ℝ), 1/(γ s-z)^2) := eq_neg_of_add_eq_zero_left hf
  rw [hh,rayField_eq]
  exact hdv.neg

end HeunSpectralTrees.Energy
