module

public import HeunSpectralTrees.LowContact.OuterCut

@[expose] public section

/-! # Transformation of the moment densities at a contact -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i l : Fin (k+1)} {t : ℝ}

theorem swap_first_tip (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :
    tips (swapLog Q i) i = tips Q (i+1) := by
  simpa only [right_swap] using swap_tip Q i (i+1)

theorem swap_second_tip (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :
    tips (swapLog Q i) (i+1) = tips Q i := by
  simpa only [left_swap] using swap_tip Q i i

theorem prefactor_first (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (n : ℕ) (t : ℝ) :
    winding i * prefactor Q (i+1) n t = prefactor (swapLog Q i) i n t := by
  rw [prefactor,prefactor,swap_first_tip,winding,swapLog,ite_eq_left rfl,add_div,Complex.exp_add]
  ring

theorem prefactor_second (hk : 0 < k) (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (n : ℕ) (t : ℝ) :
    prefactor Q i n t = winding i * prefactor (swapLog Q i) (i+1) n t := by
  rw [prefactor,prefactor,swap_second_tip,winding,swapLog,ite_eq_right (next_ne hk i),
    ite_eq_left rfl,sub_div,Complex.exp_sub]
  have hn := Complex.exp_ne_zero (jump i/k)
  field_simp

theorem raw_other (h : LowRadial.gap Q i = 0) (hl : l ≠ i) (hl' : l ≠ i+1) (n : ℕ) (t : ℝ) :
    rawCut Q l n t = rawCut (swapLog Q i) l n t := by
  rw [rawCut,rawCut,banks_other h hl hl',prefactor,prefactor,tips,tips,swapLog,
    ite_eq_right hl,ite_eq_right hl']

theorem raw_near (hk : 0 < k) (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (hr : (Q i).re < (Q (i+1)).re) (n : ℕ) (ht : t ∈ core) :
    rawCut Q i n t = winding i * rawCut (swapLog Q i) (i+1) n t := by
  rw [rawCut,rawCut,banks_near hk hQ h hr ht,prefactor_second hk,mul_assoc]

theorem raw_before (hk : 0 < k) (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (n : ℕ) (ht : t < cutRate Q i) :
    winding i * rawCut Q (i+1) n t = rawCut (swapLog Q i) i n t := by
  rw [rawCut,rawCut,banks_before hk hQ h ht,← mul_assoc,prefactor_first]

theorem raw_beyond (hk : 0 < k) (h : LowRadial.gap Q i = 0)
    (n : ℕ) (ht : cutRate Q i < t) :
    winding i * rawCut Q (i+1) n t = phase k 2 * rawCut (swapLog Q i) i n t := by
  rw [rawCut,rawCut,banks_beyond hk h ht,← mul_assoc,prefactor_first]
  ring

end Broken
end HeunSpectralTrees.LowContact.Motion
