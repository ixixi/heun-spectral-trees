module

public import HeunSpectralTrees.Finite.LowBanks

@[expose] public section

/-! # The principal determination at an unobstructed radius -/

namespace HeunSpectralTrees.Finite.Low.Five

open LowRadial LowContact LowContact.Motion Set Complex
open scoped Real ComplexConjugate

noncomputable section

variable {b : Bool} {i j l : Label} {q : ListOfLogs} {t : ℝ}

theorem lower_log {z : ℂ} (hs : exp z ∈ slitPlane) (hl : -π ≤ z.im) : -π < z.im := by
  refine hl.lt_of_ne ?_
  intro h
  have he : exp z = -(Real.exp z.re : ℂ) := by
    conv => lhs; rw [← re_add_im z,exp_add,← h,ofReal_neg,neg_mul,exp_neg,exp_pi_mul_I]
    simp
  rw [he] at hs
  rcases hs with h|h
  · rw [neg_re,ofReal_re] at h
    linarith [Real.exp_pos z.re]
  exact h (by rw [neg_im,ofReal_im,neg_zero])

theorem sheet_clear (h : Good q) (ht : 0 ≤ t)
    (hs : LowRadial.side q j l t ∈ slitPlane) :
    sheet q j l t = (LowRadial.side q j l t)^(-((4:ℂ)⁻¹)) := by
  let z := (LowRadial.tilt q j l:ℂ)*I + log (turned q j l t)
  have hn := slitPlane_ne_zero hs
  have hw := turned_ne hn
  have hz : exp z = LowRadial.side q j l t := by
    unfold z
    rw [exp_add,exp_log hw,turned,← mul_assoc,← exp_add,add_neg_cancel,
      exp_zero,one_mul]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (tilt_bound h j l)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr (turned_nonneg h j l ht))
  have he : z = log (LowRadial.side q j l t) := by
    rw [← hz, log_exp]
    · apply lower_log (hz.symm ▸ hs)
      simp only [z,add_im,mul_I_im,ofReal_re,log_im]; linarith
    simp only [z,add_im,mul_I_im,ofReal_re,log_im]; linarith
  rw [sheet,cpow_def_of_ne_zero hw,cpow_def_of_ne_zero hn,← exp_add,← add_mul,
    ← he,Nat.cast_ofNat]

theorem stock_clear (h : Good q) (ht : t ∈ core)
    (hsep : Separate (site b i q j) (site b i q l) ∨ ‖site b i q j‖ ≤ ‖site b i q l‖) :
    stock b i q j l t = (1-(t:ℂ)*site b i q j/site b i q l)^(-((4:ℂ)⁻¹)) := by
  have hs : 1-(t:ℂ)*site b i q j/site b i q l ∈ slitPlane := by
    rcases hsep with hh|hh
    · exact hh.slit ht.1.le
    rw [sub_eq_add_neg]
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_neg,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le,
      div_lt_one (norm_pos_iff.mpr (site_ne _ _ _ _))]
    exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr (site_ne _ _ _ _)) ht.2).trans_le hh
  rw [← stock_argument] at hs ⊢
  have hh : LowRadial.side q (index b i j) (index b i l) t ∈ slitPlane := by
    cases b
    · simpa only [slitPlane,Set.mem_ofPred_eq,view_false,conj_re,conj_im,ne_eq,
        neg_eq_zero] using hs
    exact hs
  rw [stock,sheet_clear h ht.1.le hh]
  cases b
  · simp only [view_false,conj_cpow _ _ (slitPlane_arg_ne_pi hh),map_neg,map_inv₀,
      map_ofNat]
  rfl

end
end HeunSpectralTrees.Finite.Low.Five
