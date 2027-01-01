module

public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section

/-! # Analytic continuation across a horizontal join, including the tip -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set MeasureTheory

noncomputable section

variable {f : ℂ → ℂ} {V : Set ℂ} {a : ℝ}

def boundarySum (f : ℂ → ℂ) (x t u v : ℝ) :=
  (∫ s in x..t, f (s+u*I)) - (∫ s in x..t, f (s+v*I)) +
    I • (∫ y in u..v, f (t+y*I)) - I • (∫ y in u..v, f (x+y*I))

theorem one_side (hc : ContinuousOn f V)
    (hd : ∀ z ∈ V, z.im ≠ a → DifferentiableAt ℂ f z)
    {x t u v : ℝ} (hs : uIcc x t ×ℂ uIcc u v ⊆ V)
    (ha : a ∉ Ioo (min u v) (max u v)) :
    boundarySum f x t u v = 0 := by
  refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
    (⟨x,u⟩:ℂ) (⟨t,v⟩:ℂ) (hc.mono hs) ?_
  intro z hz
  have h₁ : z ∈ V := hs ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  exact (hd _ h₁ (fun h => ha (h ▸ hz.2))).differentiableWithinAt

theorem split_boundary (hc : ContinuousOn f V)
    {x t u v : ℝ} (hs : uIcc x t ×ℂ uIcc u v ⊆ V) (ha : a ∈ uIcc u v) :
    boundarySum f x t u v = boundarySum f x t u a + boundarySum f x t a v := by
  have hi (s : ℝ) (hx : s ∈ uIcc x t) :
      ContinuousOn (fun y : ℝ => f (s+y*I)) (uIcc u v) := by
    refine hc.comp (f := fun y : ℝ => s+y*I) (by fun_prop) ?_
    intro y hy
    exact hs ⟨by simpa,by simpa⟩
  have hh (s : ℝ) (hx : s ∈ uIcc x t) := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hi s hx).mono (uIcc_subset_uIcc_left ha)).intervalIntegrable
    ((hi s hx).mono (uIcc_subset_uIcc_right ha)).intervalIntegrable
  unfold boundarySum
  rw [← hh _ left_mem_uIcc,← hh _ right_mem_uIcc,smul_add,smul_add]
  abel

theorem across (hV : IsOpen V) (hc : ContinuousOn f V)
    (hd : ∀ z ∈ V, z.im ≠ a → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f V := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hV).mp ⟨?_,hc⟩
  intro z w hs
  rw [← add_eq_zero_iff_eq_neg,wedgeIntegral_add_wedgeIntegral_eq]
  change boundarySum f z.re w.re z.im w.im = 0
  by_cases ha : a ∈ uIcc z.im w.im
  · rw [split_boundary hc hs ha]
    have h₁ : uIcc z.re w.re ×ℂ uIcc z.im a ⊆ V :=
      fun _ hz => hs ⟨hz.1,uIcc_subset_uIcc_left ha hz.2⟩
    have h₂ : uIcc z.re w.re ×ℂ uIcc a w.im ⊆ V :=
      fun _ hw => hs ⟨hw.1,uIcc_subset_uIcc_right ha hw.2⟩
    rw [one_side hc hd h₁,one_side hc hd h₂,add_zero]
    · rcases le_total a w.im with h|h
      · simp [min_eq_left h]
      simp [max_eq_left h]
    · rcases le_total z.im a with h|h
      · simp [max_eq_right h]
      simp [min_eq_right h]
  exact one_side hc hd hs fun h => ha (Ioo_subset_Icc_self h)

end
end HeunSpectralTrees.Finite.High.Strip
