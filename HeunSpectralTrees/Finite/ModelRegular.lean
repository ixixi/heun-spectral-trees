module

public import HeunSpectralTrees.Finite.ModelBasic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-! # Regularity of the model up to the sides -/

namespace HeunSpectralTrees.Finite.Model

open Set Complex Selection
open scoped Real ComplexConjugate

noncomputable section

variable {k : ℕ} {L : ℝ} {w : ℂ} (hk : 2 ≤ k) (hl : 0 < L)

include hk hl

theorem slope_cut (i : Bool) (h : w ∈ closure (modelHalf k L i)) :
    (1-w/bothTips k L i).arg ≠ π := by
  cases i
  · exact tip_cut hk hl h
  have hx := tip_cut hk hl (reflect_closed.mp h)
  change (1-w/conj (wedgeTip k L)).arg ≠ π
  rw [show 1-w/conj (wedgeTip k L) = conj (1-conj w/wedgeTip k L) by simp,arg_conj,
    ite_eq_right hx]
  exact (neg_lt.mpr (neg_pi_lt_arg _)).ne

theorem slit (i : Bool) (h : w ∈ closure (modelHalf k L i)) (hn : w ≠ bothTips k L i) :
    1-w/bothTips k L i ∈ slitPlane := by
  have ht : bothTips k L i ≠ 0 := fun e => tip_im hk hl i (by rw [e,zero_im])
  exact mem_slitPlane_iff_arg.mpr
    ⟨slope_cut hk hl i h,fun e => hn ((div_eq_one_iff_eq ht).mp (sub_eq_zero.mp e).symm)⟩

theorem cont (i : Bool) : ContinuousOn (modelMap k L i) (closure (modelHalf k L i)) := by
  intro w hw
  have hr := arg_lt_pi_iff.mp ((arg_le_pi _).lt_of_ne (slope_cut hk hl i hw))
  have hc : ContinuousAt (fun z : ℂ => 1-z/bothTips k L i) w := by fun_prop
  exact ((continuousAt_cpow_const_of_re_pos (w := (exponent k:ℂ)) hr
    (exponent_pos hk)).comp (f := fun z : ℂ => 1-z/bothTips k L i) hc).continuousWithinAt

theorem regular (i : Bool) (h : w ∈ closure (modelHalf k L i)) (hn : w ≠ bothTips k L i) :
    AnalyticAt ℂ (modelMap k L i) w ∧ deriv (modelMap k L i) w ≠ 0 := by
  have ht : bothTips k L i ≠ 0 := fun e => tip_im hk hl i (by rw [e,zero_im])
  have hs := slit hk hl i h hn
  have hx := (mem_slitPlane_iff_arg.mp hs).2
  have hb : (exponent k:ℂ) ≠ 0 := ofReal_ne_zero.mpr (exponent_pos hk).ne'
  have ha : AnalyticAt ℂ (fun z : ℂ => 1-z/bothTips k L i) w := by
    simp_rw [div_eq_mul_inv]
    fun_prop
  have hd := (((hasDerivAt_id' w).div_const (bothTips k L i)).const_sub 1).cpow_const
    (c := (exponent k:ℂ)) hs
  refine ⟨ha.cpow analyticAt_const hs,?_⟩
  change deriv (fun z : ℂ => (1-z/bothTips k L i)^(exponent k:ℂ)) w ≠ 0
  rw [hd.deriv]
  exact mul_ne_zero (mul_ne_zero hb (cpow_ne_zero_iff.mpr (Or.inl hx)))
    (neg_ne_zero.mpr (div_ne_zero one_ne_zero ht))

end
end HeunSpectralTrees.Finite.Model
