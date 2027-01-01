module

public import HeunSpectralTrees.Finite.HighDirection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Quantitative angular separation and linear interpolation -/

namespace HeunSpectralTrees.Finite.High

open scoped ComplexConjugate

noncomputable section

namespace Pair

variable {a : Pair} {z w : ℂ}

theorem Close.interpolate (h : a.Close z w) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    a.Close (a.plus+(t:ℂ)*(z-a.plus)) (a.minus+(t:ℂ)*(w-a.minus)) := by
  intro p q hp hp' hq hq'
  have he : weighted p q (a.plus+(t:ℂ)*(z-a.plus)-a.plus)
      (a.minus+(t:ℂ)*(w-a.minus)-a.minus) =
      (t:ℂ)*weighted p q (z-a.plus) (w-a.minus) := by unfold weighted; ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans_lt (h p q hp hp' hq hq')

theorem Close.arg_negative (h : a.Close z w) : (z/w).arg < 0 := by
  have hw : w ≠ 0 := by
    intro hw
    simpa [hw] using h.real_parts.2
  rw [Complex.arg_neg_iff,Complex.div_im,← sub_div]
  refine div_neg_of_neg_of_pos ?_ (Complex.normSq_pos.mpr hw)
  have h₁ := h.clockwise
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im] at h₁
  linarith only [h₁]

theorem Close.modulus (h : a.Close z w) : ‖w‖ < 2*a.R := by
  have h₁ := h.one_axis.2
  have hc : a.c ≤ 1 := by nlinarith only [a.unit,sq_nonneg a.s]
  have h₂ := a.goal_le.trans (mul_le_of_le_one_right a.posR.le hc)
  have h₃ := norm_add_le (w-a.minus) a.minus
  rw [sub_add_cancel,a.modulus_minus] at h₃
  linarith only [h₁,h₂,h₃,a.pose]

theorem Close.angle (h : a.Close z w) : a.e < 2*a.R*(-(z/w).arg) := by
  have hz : z ≠ 0 := by
    intro hz
    simpa [hz] using h.real_parts.1
  have hw : w ≠ 0 := by
    intro hw
    simpa [hw] using h.real_parts.2
  have hz' := norm_pos_iff.mpr hz
  have hw' := norm_pos_iff.mpr hw
  let m := max ‖z‖ ‖w‖
  let p := ‖w‖/m
  let q := ‖z‖/m
  have hm : 0 < m := hz'.trans_le (le_max_left _ _)
  have hp : 0 < p := div_pos hw' hm
  have hq : 0 < q := div_pos hz' hm
  have hp' : p ≤ 1 := (div_le_one hm).mpr (le_max_right _ _)
  have hq' : q ≤ 1 := (div_le_one hm).mpr (le_max_left _ _)
  have h1 : p = 1 ∨ q = 1 := by
    rcases le_total ‖z‖ ‖w‖ with e|e
    · left
      rw [show p = ‖w‖/‖w‖ by unfold p m; rw [max_eq_right e], div_self hw'.ne']
    · right
      rw [show q = ‖z‖/‖z‖ by unfold q m; rw [max_eq_left e], div_self hz'.ne']
  have hsep := h.separation hp.le hp' hq.le hq' h1
  have he : (q:ℂ) = (p:ℂ)*(‖z/w‖:ℂ) := by
    rw [← Complex.ofReal_mul, norm_div]
    congr 1
    unfold p q
    field_simp
  have hnorm : weighted p q z w =
      (q:ℂ)*w*(Complex.exp (Complex.I*((z/w).arg:ℂ))-1) := by
    unfold weighted
    rw [he,mul_comm Complex.I]
    let u := Complex.exp (((z/w).arg:ℂ)*Complex.I)
    calc
      _ = (p:ℂ)*w*(z/w) - (p:ℂ)*↑‖z/w‖*w := by field_simp
      _ = _ := by
        have ha : (‖z/w‖:ℂ)*u = z/w := Complex.norm_mul_exp_arg_mul_I _
        change _ = (p:ℂ)*↑‖z/w‖*w*(u-1)
        linear_combination -(p:ℂ)*w*ha
  have ht := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (z/w).arg)
  rw [Real.norm_eq_abs,abs_of_neg h.arg_negative] at ht
  rw [hnorm,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hq.le] at hsep
  exact hsep.trans_le (mul_le_mul
    ((mul_le_of_le_one_left hw'.le hq').trans h.modulus.le) ht (norm_nonneg _)
    (mul_nonneg (by norm_num) a.posR.le))

end Pair
end
end HeunSpectralTrees.Finite.High
