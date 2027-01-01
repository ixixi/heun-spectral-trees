module

public import HeunSpectralTrees.LowContact.RawCut
public import HeunSpectralTrees.LowContact.CutRate
public import HeunSpectralTrees.LowContact.SheetSwap

@[expose] public section

/-! # The common initial segment on adjacent radial arms -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i : Fin (k+1)} {t : ℝ}

theorem side_scale (h : LowRadial.gap Q i = 0) (m : Fin (k+1)) (t : ℝ) :
    LowRadial.side Q (i+1) m (cutRate Q i * t) = LowRadial.side Q i m t := by
  rw [side_formula,side_formula,Complex.ofReal_mul,mul_comm (cutRate Q i:ℂ),mul_assoc,rate_tip h]

theorem side_self (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (t : ℝ) :
    LowRadial.side Q i i t = ↑(1-t) := by simp [LowRadial.side]

theorem side_near (h : LowRadial.gap Q i = 0) (t : ℝ) :
    LowRadial.side Q i (i+1) t = ↑(1-cutRate Q i*t) := by
  rw [← side_scale h,side_self]

theorem side_far (h : LowRadial.gap Q i = 0) (t : ℝ) :
    LowRadial.side Q (i+1) i t = ↑(1-t/cutRate Q i) := by
  simpa only [mul_div_cancel₀ _ (rate_pos Q i).ne'] using
    (side_scale h i (t/cutRate Q i)).trans (side_self Q i _)

theorem rate_mul (hr : (Q i).re < (Q (i+1)).re) (ht : t ∈ core) :
    cutRate Q i*t ∈ core := by
  have hd := rate_inside hr
  exact ⟨mul_pos hd.1 ht.1,(mul_le_of_le_one_left ht.1.le hd.2.le).trans_lt ht.2⟩

theorem banks_scale (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (hr : (Q i).re < (Q (i+1)).re) (ht : t ∈ core) :
    banks Q (i+1) (cutRate Q i*t) = banks Q i t := by
  apply Finset.prod_congr rfl
  intro m _
  by_cases e : m = i
  · subst m
    have he := sub_pos.mpr ht.2
    have hs := (side_scale h i t).trans (side_self Q i t)
    exact (sheet_pos hQ he hs).trans (sheet_pos hQ he (side_self Q i t)).symm
  by_cases e' : m = i+1
  · subst m
    have he := sub_pos.mpr (rate_mul hr ht).2
    exact (sheet_pos hQ he (side_self Q (i+1) _)).trans (sheet_pos hQ he (side_near h t)).symm
  exact same_sheet (tilt_away h e e').symm (side_scale h m t)

theorem prefix_cut (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (hr : (Q i).re < (Q (i+1)).re) (n : ℕ) (ht : t ∈ core) :
    (cutRate Q i:ℂ) * (winding i * rawCut Q (i+1) n (cutRate Q i*t)) = rawCut Q i n t := by
  have hx : (↑(cutRate Q i*t):ℂ)*tips Q (i+1) = (t:ℂ)*tips Q i := by
    rw [Complex.ofReal_mul,mul_comm (cutRate Q i:ℂ),mul_assoc,rate_tip h]
  rw [rawCut,banks_scale hQ h hr ht,rawCut,prefactor,prefactor,hx,Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (rate_pos Q i).le ht.1.le,← rate_root h]
  rw [← rate_tip h];ring

end Broken
end HeunSpectralTrees.LowContact.Motion
