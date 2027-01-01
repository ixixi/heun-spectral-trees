module

public import HeunSpectralTrees.LowContact.StockIntegral

@[expose] public section

/-! # Signs, products and off-axis factors in both orientations -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low.Five
open scoped ComplexConjugate
variable {b : Bool} {i j l u : Pole} {q : Pole → ℂ} {s t a c x R A B : ℝ} {F : ℝ → ℂ}

theorem forward_step (hw : width b i q j = 0) :
    Step b i q (j+1) j 1 := by
  have hh : LowRadial.gap q (edge b i j) = 0 := (div_eq_zero_iff.mp hw).resolve_right pi_pos.ne'
  have he := step_site b i j
  cases b
  · have h₁ : index false i j = edge false i j+1 := he
    rw [Step,h₁,show index false i (j+1)=edge false i j from rfl,
      tilt_before (by decide) hh]
    simp [stepAngle]
  have h₁ : index true i (j+1) = edge true i j+1 := he
  rw [Step,h₁,show index true i j=edge true i j from rfl,
    tilt_after (by decide) hh]
  simp [stepAngle]

theorem reverse_step (hw : width b i q j = 0) :
    Step b i q j (j+1) (-1) := by
  have hh : LowRadial.gap q (edge b i j) = 0 := (div_eq_zero_iff.mp hw).resolve_right pi_pos.ne'
  have he := step_site b i j
  cases b
  · have h₁ : index false i j = edge false i j+1 := he
    rw [Step,h₁,show index false i (j+1)=edge false i j from rfl,
      tilt_after (by decide) hh]
    simp [stepAngle]
  have h₁ : index true i (j+1) = edge true i j+1 := he
  rw [Step,h₁,show index true i j=edge true i j from rfl,
    tilt_before (by decide) hh]
  simp [stepAngle]

theorem stock_five (b : Bool) (i : Pole) (q : Pole → ℂ) (j : Pole) (t : ℝ) :
    (∏ l, stock b i q j l t) =
      stock b i q j 0 t * stock b i q j 1 t * stock b i q j 2 t *
      stock b i q j 3 t * stock b i q j 4 t := by
  rw [show (Finset.univ : Finset Pole) = {0,1,2,3,4} from by decide]
  simp [mul_assoc]

theorem slanted_stock (hQ : Good q) (hj : Phase (site b i q j) a)
    (hl : Phase (site b i q l) c) (hl₁ : -2 < a-c) (hl₂ : a-c < 2) (hne : a ≠ c)
    (ht : t ∈ core) :
    stock b i q j l t = slanted a (site b i q l) (t*taken b i q j) := by
  rw [stock_clear hQ ht (.inl (hj.separate hl hl₁ hl₂ hne)),slanted,LowContact.kernel,
    Complex.ofReal_ofNat,div_div_eq_mul_div,Complex.ofReal_mul,mul_assoc (t:ℂ)]
  rw [show (taken b i q j:ℂ)*turn a = site b i q j from hj.2.symm]

end Broken
end HeunSpectralTrees.LowContact.Motion
