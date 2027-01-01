module

public import HeunSpectralTrees.Finite.LowStock

@[expose] public section

/-! # Relative logarithms through the change in labelling -/

namespace HeunSpectralTrees.Finite.Low.Five

open LowRadial LowContact LowContact.Motion LowContact.Motion.Broken Set Complex
open scoped Real ComplexConjugate

noncomputable section

def level (b : Bool) (i : Label) (q : ListOfLogs) (j : Label) : ℂ :=
  ↑(Real.log ‖site b i q j‖) + (↑(π*bearing b i q j) : ℂ)*I

def rise (q : ListOfLogs) (j : Label) := q (j+1) + jump j - q j

theorem site_phase (b : Bool) (i : Label) (q : ListOfLogs) (j : Label) :
    Phase (site b i q j) (bearing b i q j) := by
  fin_cases j
  · exact y_phase b i q
  · exact x_phase b i q
  · exact b_phase b i q
  · exact base_phase b i q
  · exact z_phase b i q

theorem exp_level (b : Bool) (i : Label) (q : ListOfLogs) (j : Label) :
    exp (level b i q j) = site b i q j := by
  rw [level,exp_add,← ofReal_exp,Real.exp_log (norm_pos_iff.mpr (site_ne _ _ _ _))]
  exact (site_phase b i q j).2.symm

theorem bearing_step (b : Bool) (i : Label) (q : ListOfLogs) (j : Label) (hj : j < 4) :
    bearing b i q (j+1) - bearing b i q j = width b i q j := by
  fin_cases j <;> first | contradiction | norm_num [bearing]

theorem exp_rise (q : ListOfLogs) (j : Label) : exp (rise q j) = tips q (j+1) / tips q j := by
  rw [rise,exp_sub,exp_add,jump_exp,mul_one]; rfl

theorem exp_view (b : Bool) (z : ℂ) : exp (view b z) = view b (exp z) := by
  cases b <;> simp only [view_true,view_false,exp_conj]

theorem view_rise (b : Bool) (i : Label) (q : ListOfLogs) (j : Label) (hj : j < 4) :
    view b (rise q (edge b i j)) =
      if b then level b i q (j+1) - level b i q j else level b i q j - level b i q (j+1) := by
  have hs := step_site b i j
  have hr : exp (view b (rise q (edge b i j))) =
      exp (if b then level b i q (j+1) - level b i q j else level b i q j - level b i q (j+1)) := by
    rw [exp_view,exp_rise]
    cases b
    · simp only [Bool.false_eq_true,ite_false,exp_sub,exp_level,site_ratio]
      rw [show index false i j = edge false i j + 1 from hs]; rfl
    simp only [ite_true,exp_sub,exp_level,site_ratio]
    rw [show index true i (j+1) = edge true i j + 1 from hs]; rfl
  apply Complex.ext
  · exact Real.exp_injective (by rw [← norm_exp,← norm_exp,hr])
  have hu := congrArg (π * ·) (bearing_step b i q j hj)
  rw [width,mul_div_cancel₀ _ Real.pi_pos.ne',LowRadial.gap] at hu
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,level,sub_im,add_im,
    mul_I_im,ofReal_im,ofReal_re,rise,view_true,view_false,conj_im,jump_im] <;> linarith

end
end HeunSpectralTrees.Finite.Low.Five
