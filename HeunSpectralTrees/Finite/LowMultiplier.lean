module

public import HeunSpectralTrees.Finite.LowPrefix

@[expose] public section

/-! # Advancing one label multiplies the common factor by minus i -/

namespace HeunSpectralTrees.Finite.Low.Five

open MeasureTheory LowRadial LowContact LowContact.Motion LowContact.Motion.Broken Set Complex
open scoped Real ComplexConjugate

noncomputable section

theorem multiplier_step (b : Bool) (i : Label) (q : ListOfLogs) (j : Label) (hj : j < 4) :
    multiplier b i q (j+1) = -I * multiplier b i q j := by
  have hs := step_site b i j
  have he := congrArg (view b) (initial_step q (edge b i j))
  rw [map_mul,map_mul,map_neg,root_view,view_rise b i q j hj] at he
  unfold multiplier
  cases b
  · simp only [Bool.false_eq_true,ite_false,root_sub] at he hs
    rw [hs,he,show view false I = -I by rw [view_false,conj_I],neg_neg,
      show edge false i j = index false i (j+1) from rfl]
    field_simp [root_ne]
    linear_combination view false (initialFactor q (index false i (j+1))) * Complex.I_sq
  simp only [ite_true,root_sub] at he hs
  rw [hs,he,view_true I,show edge true i j = index true i j from rfl]
  field_simp [root_ne]

theorem view_integral (b : Bool) (f : ℝ → ℂ) :
    view b (∫ t in core, f t) = ∫ t in core, view b (f t) := by
  cases b
  · simp only [view_false,integral_conj]
  rfl

theorem view_root (b : Bool) {t : ℝ} (ht : 0 ≤ t) :
    view b ((t:ℂ)^((4:ℂ)⁻¹)) = ((t:ℂ)^((4:ℂ)⁻¹)) := by
  rw [show ((4:ℂ)⁻¹) = (↑((4:ℝ)⁻¹) : ℂ) by simp,← ofReal_cpow ht,view_real]

end
end HeunSpectralTrees.Finite.Low.Five
