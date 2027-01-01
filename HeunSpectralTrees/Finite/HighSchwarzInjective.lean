module

public import HeunSpectralTrees.Finite.HighSchwarzPrimitive
public import HeunSpectralTrees.Finite.HighSchwarzAngle

@[expose] public section

/-! # Injectivity by projecting every secant onto its initial direction -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set
open scoped Real

noncomputable section

variable {k : ℕ} {r : ℝ}

theorem U_injective (hk : 2 < k) (hr : 0 < r) : InjOn (U k r) (slit k) := by
  intro z hz w hw he
  by_contra h
  have hn := sub_ne_zero.mpr (Ne.symm h)
  let p (t : ℝ) := z + (t:ℂ)*(w-z)
  have hp (t : ℝ) (ht : t ∈ Icc 0 1) : p t ∈ slit k := by
    change 0 < z.im ∧ z.im < π/k at hz
    change 0 < w.im ∧ w.im < π/k at hw
    simp only [p,slit,mem_ofPred_eq,add_im,mul_im,ofReal_re,ofReal_im,zero_mul,
      add_zero,sub_im]
    rw [show z.im + t*(w.im-z.im) = (1-t) • z.im + t • w.im by simp only [smul_eq_mul]; ring]
    exact convex_Ioo (𝕜 := ℝ) _ _ hz hw (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  let f (t : ℝ) := (U k r (p t)/(w-z)).re
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt f (D k r (p t)).re t := by
    have hc := (U_deriv (by omega) hr (hp t ht)).comp_of_eq t
      (((hasDerivAt_id' t).ofReal_comp.mul_const (w-z)).const_add z) rfl
    have hd' := hc.div_const (w-z)
    rw [ofReal_one,one_mul,mul_div_cancel_right₀ _ hn] at hd'
    exact reCLM.hasFDerivAt.comp_hasDerivAt t hd'
  have hm := strictMonoOn_of_hasDerivWithinAt_pos
    (f := f) (f' := fun t => (D k r (p t)).re) (convex_Icc 0 1)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => D_re hk hr (hp t (interior_subset ht)))
  have hlt := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  simp [f,p,he] at hlt

end
end HeunSpectralTrees.Finite.High.Strip
