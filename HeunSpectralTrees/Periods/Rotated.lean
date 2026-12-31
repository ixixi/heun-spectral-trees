module

public import HeunSpectralTrees.Periods.Reflection
public import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Tactic.Ring

/-! # Rotation preserves the completed metric and level sets -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Geometry Polynomial MeasureTheory Filter Set

variable {k : ℕ} {b : ℂ} {Q : ℂ[X]}

theorem rotation_ratio (d : Q.natDegree = k+1) (h : ‖b‖ = 1) (t z : ℂ) :
    (b*z-b*t)/(Q.scaleRoots b).eval (b*z) = (z-t)/Q.eval z / b^k := by
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (h ▸ one_ne_zero)
  rw [scaleRoots_eval_mul,d,pow_succ,← mul_sub,div_div,
    show b^k*b*Q.eval z = b*(Q.eval z*b^k) by ring,mul_div_mul_left _ _ hb]

theorem rotation_density (d : Q.natDegree = k+1) (h : ‖b‖ = 1) (t z : ℂ) :
    density k (Q.scaleRoots b) (b*t) (b*z) = density k Q t z := by
  rw [density,density,rotation_ratio d h,norm_div,norm_pow,h,one_pow,div_one]

theorem rotation_height (d : Q.natDegree = k+1) (h : ‖b‖ = 1) (t z : ℂ) :
    endHeight k (Q.scaleRoots b) (b*t) (b*z) = endHeight k Q t z := by
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (h ▸ one_ne_zero)
  rw [endHeight,endHeight,norm_mul,h,one_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  dsimp only
  rw [mul_left_comm (u:ℂ) b z, mul_div_assoc,rotation_ratio d h,mul_pow,
    mul_comm (b^k),mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ hb),
    ← mul_div_assoc]

theorem rotation_level (d : Q.natDegree = k+1) (h : ‖b‖ = 1) (t : ℂ) (L : ℝ) :
    MapsTo (b * ·) (highLevel k Q t L) (highLevel k (Q.scaleRoots b) (b*t) L) := by
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (h ▸ one_ne_zero)
  intro z hz
  simpa only [highLevel,mem_ofPred_eq,norm_mul,h,one_mul,rotation_height d h,
    roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hb),Multiset.map_map,Function.comp_def]
    using (show z ∈ highLevel k Q t L from hz)

theorem rotation_costs (d : Q.natDegree = k+1) (h : ‖b‖ = 1) (t z : ℂ) {S T : Set ℂ}
    (hm : MapsTo (b * ·) S T) :
    pathCosts k Q t z S ⊆ pathCosts k (Q.scaleRoots b) (b*t) (b*z) T := by
  rintro r ⟨L,v,hL,hv,hz,hf,hr⟩
  have he (x : ℝ) : b*z+(∫ u in (0:ℝ)..x, b*v u) = b*(z+∫ u in (0:ℝ)..x, v u) := by
    rw [intervalIntegral.integral_const_mul,mul_add]
  refine ⟨L,fun x => b*v x,hL,hv.const_mul _,?_,?_,?_⟩
  · rw [he]
    exact hm hz
  · simp only [he,rotation_density d h,norm_mul,h,one_mul]
    exact hf
  · simp only [he,rotation_density d h,norm_mul,h,one_mul]
    exact hr

theorem rotation_distance (d : Q.natDegree = k+1) (h : ‖b‖ = 1) (t z : ℂ) {S T : Set ℂ}
    (hm : MapsTo (b * ·) S T) (hn : MapsTo (b⁻¹ * ·) T S) :
    distanceTo k (Q.scaleRoots b) (b*t) (b*z) T = distanceTo k Q t z S := by
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (h ▸ one_ne_zero)
  have hd : (Q.scaleRoots b).natDegree = k+1 := by rw [natDegree_scaleRoots,d]
  have he := rotation_costs hd (by rw [norm_inv,h,inv_one] : ‖b⁻¹‖ = 1) (b*t) (b*z) hn
  rw [← scaleRoots_mul,mul_inv_cancel₀ hb,scaleRoots_one,inv_mul_cancel_left₀ hb,
    inv_mul_cancel_left₀ hb] at he
  exact congrArg sInf (he.antisymm (rotation_costs d h t z hm))

end HeunSpectralTrees.Periods
