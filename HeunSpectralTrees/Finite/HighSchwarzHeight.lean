module

public import HeunSpectralTrees.Finite.HighSchwarzTop
public import HeunSpectralTrees.Finite.HighSchwarzSides
public import HeunSpectralTrees.Finite.HighSchwarzAngle

@[expose] public section

/-! # Height at the tip and pointwise height bounds -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

variable {k : ℕ} {r x : ℝ}

theorem tip_height (hk : 1 < k) (hr : 0 < r) :
    (U k r ((π/k:ℝ)*I)).im = r*π/k := by
  have hp : 0 < π/k := by positivity
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine le_of_forall_pos_le_add ?_
  intro ε he
  obtain ⟨x,hx,hh⟩ := ((eventually_ge_atTop (0:ℝ)).and (U_top hk hr ε he)).exists
  have h := (abs_im_le_norm _).trans (hh (π/k) (right_mem_Icc.mpr hp.le))
  simp only [sub_im,ofReal_im,sub_zero,I_mul_im,mul_re,ofReal_re,zero_mul,sub_zero,
    U_horizontal_im hk hr hx] at h
  rw [zero_add,mul_div_assoc,← mul_comm (π/k)]
  exact h

theorem increasing_height (hk : 2 < k) (hr : 0 < r) (x : ℝ) :
    StrictMonoOn (fun y : ℝ => (U k r (x+y*I)).im) (Icc 0 (π/k)) := by
  have h : 1 < k := by omega
  refine strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun y => (D k r (x+y*I)).re) (convex_Icc _ _)
    (continuous_im.comp_continuousOn (U_along h hr x)) ?_ ?_
  · intro y hy
    rw [interior_Icc] at hy
    have hz : (x:ℂ)+y*I ∈ slit k := by simpa [slit]
    have hd := (U_deriv h hr hz).comp_of_eq y
      (((hasDerivAt_id' y).ofReal_comp.mul_const I).const_add (x:ℂ)) rfl
    have hi := imCLM.hasFDerivAt.comp_hasDerivAt y hd
    simp only [ofReal_one,one_mul,imCLM_apply,mul_I_im] at hi
    exact hi.hasDerivWithinAt
  intro y hy
  rw [interior_Icc] at hy
  exact D_re hk hr (by simpa [slit])

theorem U_height (hk : 2 < k) (hr : 0 < r) {y : ℝ} (hy : y ∈ Ioo 0 (π/k)) :
    (U k r (x+y*I)).im ∈ Ioo 0 (r*π/k) := by
  have h : 1 < k := by omega
  have hm := increasing_height hk hr x
  have hy' := Ioo_subset_Icc_self hy
  have hp := (hy.1.trans hy.2).le
  have hl := hm (left_mem_Icc.mpr hp) hy' hy.1
  have hu := hm hy' (right_mem_Icc.mpr hp) hy.2
  simp only [ofReal_zero,zero_mul,add_zero,U_real,ofReal_im] at hl
  refine ⟨hl,hu.trans_le ?_⟩
  rcases le_total 0 x with hx|hx
  · exact ((U_horizontal_im h hr hx).trans (tip_height h hr)).le
  have ht := U_slant h hr hx
  have he := U_slant h hr (x := 0) le_rfl
  simp only [ofReal_zero,zero_add] at he
  have hi : ∀ w ∈ Ioo 0 (π/k), (U k r (x+w*I)).re ≤ (U k r ((w:ℂ)*I)).re := by
    intro w hw
    have hd (t : ℝ) : HasDerivAt (fun s : ℝ => (U k r (s+w*I)).re)
        (D k r (t+w*I)).re t := by
      have hz : (t:ℂ)+w*I ∈ slit k := by simpa [slit]
      have hc := (U_deriv h hr hz).comp_of_eq t
        ((hasDerivAt_id' t).ofReal_comp.add_const (w*I)) rfl
      rw [ofReal_one,mul_one] at hc
      exact reCLM.hasFDerivAt.comp_hasDerivAt t hc
    have hs := monotone_of_hasDerivAt_nonneg hd (fun t => (D_re hk hr (by simpa [slit])).le)
    simpa only [ofReal_zero,zero_add] using hs hx
  have hlim : (U k r (x+(π/k:ℝ)*I)).re ≤ (U k r ((π/k:ℝ)*I)).re := by
    have hc := fun t => continuous_re.comp_continuousOn (U_along h hr t)
    have hc' := hc 0
    simp only [ofReal_zero,zero_add] at hc'
    exact le_on_closure hi (by rw [closure_Ioo (hy.1.trans hy.2).ne]; exact hc x)
      (by rw [closure_Ioo (hy.1.trans hy.2).ne]; exact hc')
      (by rw [closure_Ioo (hy.1.trans hy.2).ne]; exact right_mem_Icc.mpr hp)
  have hp' := Real.cos_pos_of_mem_Ioo (x := π/k)
    ⟨by linarith [Real.pi_pos],alpha_small hk⟩
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hp (by linarith [alpha_small hk,Real.pi_pos])
  unfold oblique at ht he
  rw [← tip_height h hr]
  apply le_of_mul_le_mul_right _ hp'
  linarith only [he,ht,mul_le_mul_of_nonneg_right hlim hs]

end
end HeunSpectralTrees.Finite.High.Strip
