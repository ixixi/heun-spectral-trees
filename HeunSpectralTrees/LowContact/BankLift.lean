module

public import HeunSpectralTrees.LowContact.TurnedArgument

@[expose] public section

/-! # The lifted angle of each branch factor -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i j : Fin (k+1)} {t : ℝ}

theorem bankAngle_zero (hQ : Good Q) {x : ℝ} (hx : 0 < x)
    (hs : LowRadial.side Q i j t = (x:ℂ)) : bankAngle Q i j t = 0 := by
  have he := ((phase_turn (-LowRadial.tilt Q i j/π)).scale hx)
  rw [turn_radians,Complex.ofReal_neg,neg_mul,mul_comm,← hs] at he
  obtain ⟨hl,hu⟩ := abs_le.mp (tilt_bound hQ i j)
  have hh := he.arg_eq ((lt_div_iff₀ pi_pos).mpr (by linarith [pi_pos]))
    ((div_le_one pi_pos).mpr (by linarith [pi_pos]))
  rw [bankAngle,turned,hh,mul_div_cancel₀ _ pi_pos.ne',add_neg_cancel,neg_zero,zero_div]

theorem bank_self (hQ : Good Q) (i : Fin (k+1)) (ht : t ∈ core) :
    bankAngle Q i i t = 0 :=
  bankAngle_zero hQ (sub_pos.mpr ht.2) (by simp [LowRadial.side])

theorem bank_phase (hs : LowRadial.side Q i j t ≠ 0) :
    Phase (sheet Q i j t) (bankAngle Q i j t / (k:ℝ)) := by
  have he := liftPow_phase (turned Q i j t) ((turned Q i j t).arg/π) (-((k:ℝ)⁻¹))
  rw [liftPow_cpow (turned_ne hs) (mul_div_cancel₀ _ pi_pos.ne').symm,
    Complex.ofReal_neg,Complex.ofReal_inv,Complex.ofReal_natCast] at he
  have hh := phase_mul (phase_turn (-LowRadial.tilt Q i j/π/k)) he
  rw [show -LowRadial.tilt Q i j/π/k = (-LowRadial.tilt Q i j/k)/π by ring,
    turn_radians,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_natCast,
    show -(↑(LowRadial.tilt Q i j):ℂ)/k*Complex.I =
      ↑(LowRadial.tilt Q i j)*Complex.I*(-((k:ℂ)⁻¹)) by ring] at hh
  rw [sheet,bankAngle]
  convert hh using 1
  ring

def totalAngle (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (t : ℝ) :=
  ∑ j, bankAngle Q i j t

theorem product_angle (hm : t ∉ marks Q i) :
    Phase (banks Q i t) (totalAngle Q i t / (k:ℝ)) := by
  unfold banks totalAngle
  generalize (Finset.univ : Finset (Fin (k+1))) = s
  induction s using Finset.induction_on with
  | empty => simpa [turn_zero] using phase_turn 0
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj,add_div]
    exact phase_mul (bank_phase fun hz => hm (Or.inr ⟨j,(side_zero hz).symm⟩)) ih

end Broken
end HeunSpectralTrees.LowContact.Motion
