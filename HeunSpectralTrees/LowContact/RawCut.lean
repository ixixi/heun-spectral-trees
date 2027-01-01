module

public import HeunSpectralTrees.LowContact.RadialValues
public import HeunSpectralTrees.LowContact.SheetBanks

@[expose] public section

/-! # A radial moment with a symmetric product over all poles -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i : Fin (k+1)} {t : ℝ}

def banks (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (t : ℝ) := ∏ j, sheet Q i j t

def prefactor (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (n : ℕ) (t : ℝ) :=
  tips Q i * Complex.exp (Q i/k) * (t:ℂ)^((k:ℂ)⁻¹) * ((t:ℂ)*tips Q i)^n

def rawCut (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (n : ℕ) (t : ℝ) :=
  prefactor Q i n t * banks Q i t

theorem density_self (hQ : Good Q) (i : Fin (k+1)) (ht : t ∈ core) :
    (t:ℂ) * density k t = (t:ℂ)^((k:ℂ)⁻¹) * sheet Q i i t := by
  have hn : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  rw [sheet_pos hQ (sub_pos.mpr ht.2) (show LowRadial.side Q i i t = ↑(1-t) by simp [LowRadial.side]),
    Complex.ofReal_sub,Complex.ofReal_one,density,← mul_assoc,Complex.cpow_sub _ _ hn,Complex.cpow_one,
    mul_div_cancel₀ _ hn]

theorem raw_formula (hQ : Good Q) (i : Fin (k+1)) (n : ℕ) (ht : t ∈ core) :
    rawCut Q i n t =
      Complex.exp (Q i/k) * (((t:ℂ)*Complex.exp (Q i))^(n+1)*LowRadial.kernel i Q t) := by
  rw [rawCut,prefactor,banks,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),kernel_sheet,pow_succ]
  unfold tips
  linear_combination - Complex.exp (Q i/k) * ((t:ℂ)*Complex.exp (Q i))^n * Complex.exp (Q i)
    * (∏ j ∈ Finset.univ.erase i, sheet Q i j t) * density_self hQ i ht

theorem raw_integral (hQ : Good Q) (i : Fin (k+1)) (n : ℕ) :
    (∫ t in core, rawCut Q i n t) = radialMoment Q i n := by
  rw [radialMoment,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ ht => raw_formula hQ i n ht

theorem raw_integrable (hk : 1 < k) (hQ : Good Q) (i : Fin (k+1)) (n : ℕ) :
    IntegrableOn (rawCut Q i n) core := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    ((radial_track hk hQ i).integrable n)
  refine (hi.const_mul (scalar Q)⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht

  rw [raw_formula hQ i n ht]
  simp only [Arc.density,radialArc,tips,pow_succ]
  have hn := scalar_ne Q
  field_simp

end Broken
end HeunSpectralTrees.LowContact.Motion
