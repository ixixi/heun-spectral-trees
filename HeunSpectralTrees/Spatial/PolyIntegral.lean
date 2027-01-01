module

public import HeunSpectralTrees.Spatial.Polynomial

@[expose] public section

/-! # Integrating the two polynomial approximations -/

namespace HeunSpectralTrees.Spatial

open Real Set

noncomputable section

def antiD (x t : ℝ) :=
  t^2*((3-2*t)*poly1 (x*t) + (1-t)*(x*t)*poly2 (x*t))

def antiDD (x t : ℝ) :=
  t^3*((4-3*t)*poly2 (x*t) + (1-t)*(x*t)*poly3 (x*t))

theorem antiD_deriv (x t : ℝ) : HasDerivAt (antiD x) (-2*(1-t)*t*appD (x*t)) t := by
  have hi := hasDerivAt_id' t
  have ht := hi.const_mul x
  have h₁ := (poly1_deriv _).comp t ht
  have h₂ := (poly2_deriv _).comp t ht
  convert (hi.pow 2).mul ((((hi.const_mul 2).const_sub 3).mul h₁).add
    (((hi.const_sub 1).mul ht).mul h₂)) using 1
  · rfl
  · simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Function.comp_apply]
    linear_combination -t*(1-t)*poly_gen (x*t)

theorem antiDD_deriv (x t : ℝ) :
    HasDerivAt (antiDD x) (-2*(1-t)*t^2*appDD (x*t)) t := by
  have hi := hasDerivAt_id' t
  have ht := hi.const_mul x
  have h₁ := (poly2_deriv _).comp t ht
  have h₂ := (poly3_deriv _).comp t ht
  convert (hi.pow 3).mul ((((hi.const_mul 3).const_sub 4).mul h₁).add
    (((hi.const_sub 1).mul ht).mul h₂)) using 1
  · rfl
  · simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Function.comp_apply]
    linear_combination -t^2*(1-t)*poly_gen' (x*t)

theorem poly1_int (x : ℝ) :
    (∫ t in (0:ℝ)..1, -2*(1-t)*t*appD (x*t)) = poly1 x := by
  have h : Continuous (fun t => -2*(1-t)*t*appD (x*t)) := by
    unfold appD cos12
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => antiD_deriv x t)
    (h.intervalIntegrable ..)]
  norm_num [antiD]

theorem poly2_int (x : ℝ) :
    (∫ t in (0:ℝ)..1, -2*(1-t)*t^2*appDD (x*t)) = poly2 x := by
  have h : Continuous (fun t => -2*(1-t)*t^2*appDD (x*t)) := by
    unfold appDD cos12 sin11
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => antiDD_deriv x t)
    (h.intervalIntegrable ..)]
  norm_num [antiDD]

end
end HeunSpectralTrees.Spatial
