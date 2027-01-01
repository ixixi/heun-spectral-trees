module

public import HeunSpectralTrees.LowRadial.HalfAngle

@[expose] public section

/-! # Ordered values on the two banks of the cut -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
open scoped Real
noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i j : Fin (k+1)}

def sheet (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) (t : ℝ) :=
  exp (((tilt Q i j:ℂ)*I)*(-((k:ℂ)⁻¹))) * (turned Q i j t)^(-((k:ℂ)⁻¹))

theorem turned_ne {t : ℝ} (hz : side Q i j t ≠ 0) : turned Q i j t ≠ 0 :=
  mul_ne_zero (exp_ne_zero _) hz

theorem sheet_eq (hQ : Q ∈ tube k) (h : j ≠ i) {t : ℝ} (ht : 0 ≤ t) :
    sheet Q i j t = (side Q i j t)^(-((k:ℂ)⁻¹)) := by
  have hz : side Q i j t ≠ 0 := slitPlane_ne_zero (cut_slit hQ h ht)
  have hw := turned_ne hz
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (tilt_strict hQ h)
  obtain ⟨h₃,h₄⟩ := abs_le.mp <| abs_arg_le_pi_div_two_iff.mpr
    (turned_nonneg (tube_good hQ) i j ht)
  have he : (tilt Q i j:ℂ)*I + log (turned Q i j t) = log (side Q i j t) := by
    rw [← log_exp (x := (tilt Q i j:ℂ)*I + log (turned Q i j t)) (by
      simp only [add_im,mul_I_im,ofReal_re,log_im]; linarith) (by
      simp only [add_im,mul_I_im,ofReal_re,log_im]; linarith)]
    rw [exp_add,exp_log hw,turned,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  rw [sheet,cpow_def_of_ne_zero hw,cpow_def_of_ne_zero hz,← exp_add,← add_mul,he]

theorem sheet_norm (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) (t : ℝ) :
    ‖sheet Q i j t‖ = ‖side Q i j t‖ ^ (-((k:ℝ)⁻¹)) := by
  rw [sheet,norm_mul,show -((k:ℂ)⁻¹) = ↑(-((k:ℝ)⁻¹)) by simp,norm_cpow_real,norm_exp]
  simp only [mul_re,ofReal_im,ofReal_re,I_re,I_im,zero_mul,mul_zero,sub_zero,
    Real.exp_zero,one_mul]
  rw [turned,norm_mul,norm_exp]
  simp

theorem sheet_cont {t : ℝ} (hQ : Good Q) (ht : 0 ≤ t) (hz : side Q i j t ≠ 0) :
    ContinuousAt (fun p : (Fin (k+1) → ℂ) × ℝ => sheet p.1 i j p.2) (Q,t) := by
  have hm : turned Q i j t ∈ slitPlane := by
    rcases (turned_nonneg hQ i j ht).eq_or_lt with e|h
    · exact Or.inr fun hi => turned_ne hz (Complex.ext e.symm hi)
    · exact Or.inl h
  unfold sheet
  apply ContinuousAt.mul
  · unfold tilt
    fun_prop
  · refine ContinuousAt.cpow ?_ continuousAt_const ?_
    · unfold turned side tilt
      fun_prop
    exact hm

end
end HeunSpectralTrees.LowRadial
