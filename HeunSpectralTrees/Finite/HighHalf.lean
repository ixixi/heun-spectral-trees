module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-! # A half-sector and its logarithmic strip -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set
open scoped Real

noncomputable section

def H (k : ℕ) (r : ℝ) : Set ℂ :=
  {w | 0 < w.im ∧ w.im < r*π/k ∧ w.im*Real.cos (π/k) < w.re*Real.sin (π/k)}

def slit (k : ℕ) : Set ℂ := {z | z.im ∈ Ioo 0 (π/k)}

def enclosed (k : ℕ) : Set ℂ := {z | z.im ∈ Icc 0 (π/k)}

theorem open_H (k : ℕ) (r : ℝ) : IsOpen (H k r) := by
  exact (isOpen_lt continuous_const continuous_im).inter
    ((isOpen_lt continuous_im continuous_const).inter
      (isOpen_lt (continuous_im.mul continuous_const) (continuous_re.mul continuous_const)))

theorem open_slit (k : ℕ) : IsOpen (slit k) :=
  continuous_im.isOpen_preimage _ isOpen_Ioo

theorem slit_subset (k : ℕ) : slit k ⊆ enclosed k :=
  fun _ hz => Ioo_subset_Icc_self hz

end
end HeunSpectralTrees.Finite.High.Strip
