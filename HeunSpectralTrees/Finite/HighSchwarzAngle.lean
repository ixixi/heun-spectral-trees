module

public import HeunSpectralTrees.Finite.HighSchwarz

@[expose] public section

/-! # Positivity of the real and oblique components of the differential -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set
open scoped Real

noncomputable section

variable {k : ℕ} {r : ℝ} {z : ℂ}

theorem alpha_small (hk : 2 < k) : π/k < π/2 := by
  exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast hk)

theorem D_phase (hk : 0 < k) (hz : z ∈ slit k) :
    (z-log (core k z)/k).im ∈ Ioo (-(π/k)) (π/k) := by
  have h₀ : (0:ℝ) < k := by exact_mod_cast hk
  have h₁ := arg_nonneg_iff.mpr (core_nonnegative hk (slit_subset k hz))
  have h₂ := div_le_div_of_nonneg_right (arg_le_pi (core k z)) h₀.le
  rw [sub_im,← ofReal_natCast,div_ofReal_im,log_im]
  exact ⟨by linarith [hz.1], (sub_le_self _ (div_nonneg h₁ h₀.le)).trans_lt hz.2⟩

theorem D_re (hk : 2 < k) (hr : 0 < r) (hz : z ∈ slit k) :
    0 < (D k r z).re := by
  have h := D_phase (by omega) hz
  simp only [D,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,exp_re]
  exact mul_pos hr (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [h.1,alpha_small hk],h.2.trans (alpha_small hk)⟩))

theorem D_slope (hk : 2 < k) (hr : 0 < r) (hz : z ∈ slit k) :
    (D k r z).im * Real.cos (π/k) < (D k r z).re * Real.sin (π/k) := by
  have h := D_phase (by omega) hz
  have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h.2)
    (by linarith [h.1,alpha_small hk])
  rw [Real.sin_sub] at hs
  have hh := mul_pos (mul_pos hr (Real.exp_pos (z-log (core k z)/k).re)) hs
  simp only [D,mul_im,add_zero,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,exp_re,exp_im]
  linarith only [hh]

end
end HeunSpectralTrees.Finite.High.Strip
