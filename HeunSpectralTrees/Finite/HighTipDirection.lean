module

public import HeunSpectralTrees.Finite.HighSchwarzHeight

@[expose] public section

/-! # The two straight sides give a real k-th power at the tip -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

variable {k : ℕ} {r : ℝ} {z : ℂ}

def tipPoint (k : ℕ) : ℂ := (↑(π/k:ℝ):ℂ)*I

theorem tipPoint_im (k : ℕ) : (tipPoint k).im = π/k := by simp [tipPoint]

theorem tipPoint_exp (hk : 0 < k) : exp (k*tipPoint k) = -1 := by
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [tipPoint,ofReal_div,ofReal_natCast,← mul_assoc,mul_div_cancel₀ _ hn,exp_pi_mul_I]

theorem sin_alpha (hk : 1 < k) : 0 < Real.sin (π/k) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by exact_mod_cast hk))

theorem oblique_line (hk : 1 < k) (h : oblique k z = 0) :
    z = (↑(z.im/Real.sin (π/k)):ℂ)*exp (tipPoint k) := by
  have hp := sin_alpha hk
  apply Complex.ext
  · simp only [tipPoint,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,exp_ofReal_mul_I_re]
    field_simp
    unfold oblique at h
    linarith
  simp only [tipPoint,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,exp_ofReal_mul_I_im]
  rw [div_mul_cancel₀ _ hp.ne']

theorem U_tip (hk : 1 < k) (hr : 0 < r) :
    U k r (tipPoint k) = (↑(r*π/k/Real.sin (π/k)):ℂ)*exp (tipPoint k) := by
  have ho := U_slant hk hr (x := 0) le_rfl
  simp only [ofReal_zero,zero_add] at ho
  exact (oblique_line hk ho).trans (by rw [tip_height hk hr])

theorem tip_real (hk : 1 < k) (hr : 0 < r) (hz : z.im = π/k) :
    conj ((U k r z - U k r (tipPoint k))^k) = (U k r z - U k r (tipPoint k))^k := by
  have he : (z.re:ℂ)+(π/k:ℝ)*I = z := by rw [← hz,re_add_im]
  rcases le_total 0 z.re with h|h
  · have hi := U_horizontal_im hk hr h
    rw [he] at hi
    rw [map_pow]
    congr 1
    apply Complex.ext <;> simp [tipPoint,hi]
  have ho := U_slant hk hr h
  rw [he] at ho
  rw [oblique_line hk ho,U_tip hk hr,← sub_mul,mul_pow,← exp_nat_mul,
    tipPoint_exp (by omega)]
  simp only [map_mul,map_pow,map_sub,map_neg,map_one,conj_ofReal]

end
end HeunSpectralTrees.Finite.High.Strip
