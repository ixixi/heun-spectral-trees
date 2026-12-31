module
public import HeunSpectralTrees.LowContact.Pieces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Endpoint factors on the two pieces and the change of sheet -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real Set MeasureTheory Filter

variable {k A B c t : ℝ} {F : ℝ → ℂ}

theorem beta_eq {r s : ℝ} (h : t ∈ Ioo (0:ℝ) 1) :
    beta r s t = (↑(t^r*(1-t)^s):ℂ) := by
  rw [Complex.ofReal_mul,Complex.ofReal_cpow h.1.le,Complex.ofReal_cpow (sub_nonneg.mpr h.2.le),
    Complex.ofReal_sub,Complex.ofReal_one,beta]

theorem opening_eq (ha : 0 < A) (h : t ∈ Ioo (0:ℝ) 1) :
    opening k A B F t =
    (↑(A * (A*t)^(k⁻¹) * (1-A*t/A)^(-(k⁻¹)) * (1-A*t/B)^(-(k⁻¹))):ℂ) * F (A*t) := by
  rw [opening,beta_eq h,zero_div,turn_zero,mul_one,mul_div_cancel_left₀ _ ha.ne',
    Real.mul_rpow ha.le h.1.le]
  push_cast
  ring

theorem second_eq (ha : 0 < A) (hb : A < B) (h : t ∈ Ioo (0:ℝ) 1) :
    let r := A+(B-A)*t
    second k A B c F t =
    (↑((B-A) * r^(k⁻¹) * (r/A-1)^(-(k⁻¹)) * (1-r/B)^(-(k⁻¹))):ℂ) *
      turn (c/k) * F r := by
  have h₁ : (A+(B-A)*t)/A-1 = ((B-A)/A)*t := by field_simp;ring
  have h₂ : 1-(A+(B-A)*t)/B = ((B-A)/B)*(1-t) := by
    have h₃ := ha.trans hb
    field_simp
    ring
  dsimp only [second]
  rw [beta_eq h,h₁,h₂,Real.mul_rpow (div_nonneg (sub_nonneg.mpr hb.le) ha.le) h.1.le,
    Real.mul_rpow (div_nonneg (sub_nonneg.mpr hb.le) (ha.trans hb).le) (sub_nonneg.mpr h.2.le)]
  push_cast
  ring

theorem change_sheet (k A B : ℝ) (F : ℝ → ℂ) :
    tailW k A B 1 F = turn (2/k) * tailW k A B (-1) F := by
  rw [tailW,tailW,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only [second]
    rw [show 1/k = 2/k+ -1/k by ring,turn_add]
    ring

theorem turn_quarter : turn (2/4) = Complex.I := by
  rw [turn,show π*(2/4) = π/2 by ring,Complex.ofReal_div,Complex.ofReal_ofNat]
  exact Complex.exp_pi_div_two_mul_I

theorem bypass_four (A B : ℝ) (F : ℝ → ℂ) :
    prefixW 4 A B F + tailW 4 A B 1 F =
      prefixW 4 A B F + Complex.I*((prefixW 4 A B F+tailW 4 A B (-1) F)-prefixW 4 A B F) := by
  rw [change_sheet,turn_quarter,add_sub_cancel_left]

end HeunSpectralTrees.LowContact
