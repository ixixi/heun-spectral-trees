module

public import HeunSpectralTrees.LowRadial.SectorAngle

@[expose] public section

/-! # Phases and analytic continuation in a sector -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology HeunSpectralTrees.Finite.Low
open scoped Real
noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {m j : Fin (k+1)} {z : ℂ}

def rotated (Q : Fin (k+1) → ℂ) (m j : Fin (k+1)) (z : ℂ) :=
  exp (-((bank Q m j z.im:ℂ)*I)) * (1-exp (z-Q j))

theorem phase_bank (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) (z : ℂ) :
    exp (-((bank Q i j z.im:ℂ)*I)) * exp (z-Q j) =
      -(Real.exp (z-Q j).re:ℂ) * exp ((bank Q i j z.im:ℂ)*I) := by
  rw [← exp_add,ofReal_exp,neg_mul,← exp_add]
  have he := re_add_im (z-Q j)
  rw [sub_im] at he
  by_cases h : i < j
  · have e : -((bank Q i j z.im:ℂ)*I) + (z-Q j) =
        ((z-Q j).re:ℂ) + (bank Q i j z.im:ℂ)*I - (π:ℂ)*I := by
      conv_lhs => rhs; rw [← he]
      simp only [bank,ite_eq_left h,ofReal_div,ofReal_add,ofReal_sub,ofReal_mul,
        ofReal_ofNat]
      ring
    rw [e,exp_sub,exp_pi_mul_I,div_neg,div_one]
  · have e : -((bank Q i j z.im:ℂ)*I) + (z-Q j) =
        ((z-Q j).re:ℂ) + (bank Q i j z.im:ℂ)*I + (π:ℂ)*I := by
      conv_lhs => rhs; rw [← he]
      simp only [bank,ite_eq_right h,add_zero,ofReal_div,ofReal_sub,ofReal_ofNat]
      ring
    rw [e,exp_add,exp_pi_mul_I,mul_neg_one]


theorem rotated_nonneg (hQ : Good Q) (j : Fin (k+1)) (hz : z.im ∈ sector Q m) :
    0 ≤ (rotated Q m j z).re := by
  obtain ⟨hl,hu⟩ := abs_le.mp (bank_bound hQ j hz)
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hl hu
  rw [rotated,mul_sub,mul_one,phase_bank]
  rw [show -((bank Q m j z.im:ℂ)*I) = ((-bank Q m j z.im:ℝ):ℂ)*I by simp]
  simp only [sub_re,mul_re,ofReal_re,ofReal_im,neg_re,neg_im,zero_mul,sub_zero,
    exp_ofReal_mul_I_re,Real.cos_neg,neg_zero]
  exact sub_nonneg.mpr (le_trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) hc) hc)

theorem rotated_ne (m : Fin (k+1)) (he : 1-exp (z-Q j) ≠ 0) :
    rotated Q m j z ≠ 0 := mul_ne_zero (exp_ne_zero _) he

theorem factor_principal (hQ : Good Q) (j : Fin (k+1)) (hz : z.im ∈ Ioo (lo Q m) (hi Q m)) :
    factor Q m j z = (1-exp (z-Q j))^(-((k:ℂ)⁻¹)) := by
  have he := slitPlane_ne_zero (sector_slit hQ j hz)
  have hw := rotated_ne m he
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (bank_strict hQ j hz)
  obtain ⟨h₃,h₄⟩ := abs_le.mp <| abs_arg_le_pi_div_two_iff.mpr
    (rotated_nonneg hQ j (Ioo_subset_Icc_self hz))
  have hl : (bank Q m j z.im:ℂ)*I + log (rotated Q m j z) = log (1-exp (z-Q j)) := by
    rw [← log_exp (x := (bank Q m j z.im:ℂ)*I + log (rotated Q m j z)) (by
      simp only [add_im,mul_I_im,ofReal_re,log_im]; linarith) (by
      simp only [add_im,mul_I_im,ofReal_re,log_im]; linarith)]
    rw [exp_add,exp_log hw,rotated,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  change exp (((bank Q m j z.im:ℂ)*I)*(-((k:ℂ)⁻¹))) * (rotated Q m j z)^(-((k:ℂ)⁻¹)) = _
  rw [cpow_def_of_ne_zero hw,cpow_def_of_ne_zero he,← exp_add,← add_mul,hl]

theorem factor_norm (Q : Fin (k+1) → ℂ) (m j : Fin (k+1)) (z : ℂ) :
    ‖factor Q m j z‖ = ‖1-exp (z-Q j)‖ ^ (-((k:ℝ)⁻¹)) := by
  change ‖exp (((bank Q m j z.im:ℂ)*I)*(-((k:ℂ)⁻¹))) * (rotated Q m j z)^(-((k:ℂ)⁻¹))‖ = _
  rw [norm_mul,show -((k:ℂ)⁻¹) = ↑(-((k:ℝ)⁻¹)) by simp,norm_cpow_real,norm_exp]
  simp only [mul_re,ofReal_im,ofReal_re,I_re,I_im,zero_mul,mul_zero,sub_zero,
    Real.exp_zero,one_mul]
  rw [rotated,norm_mul,norm_exp]
  simp

end
end HeunSpectralTrees.LowRadial
