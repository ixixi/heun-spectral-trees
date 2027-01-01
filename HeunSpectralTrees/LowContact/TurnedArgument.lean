module

public import HeunSpectralTrees.LowContact.RawCut
public import HeunSpectralTrees.LowContact.Integrals
public import HeunSpectralTrees.LowContact.Kernel

@[expose] public section

/-! # Angular range of a bank chosen by cyclic order -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i j : Fin (k+1)} {t : ℝ}

theorem turn_radians (a : ℝ) : turn (a/π) = Complex.exp ((a:ℂ)*Complex.I) := by
  rw [turn,mul_div_cancel₀ _ pi_pos.ne']

theorem turned_sum (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) (t : ℝ) :
    let a := LowRadial.tilt Q i j
    turned Q i j t = turn (-(a/π)) + ((t*Real.exp (Q i-Q j).re : ℝ):ℂ)*turn (a/π) := by
  dsimp only
  rw [← neg_div,turn_radians,turn_radians,Complex.ofReal_neg,neg_mul,
    turned,LowRadial.side,mul_sub,mul_one,mul_left_comm _ (t:ℂ),phase_tilt,Complex.ofReal_mul]
  ring

theorem turned_arg_le (hQ : Good Q) (ht : 0 < t) :
    |(turned Q i j t).arg| ≤ |LowRadial.tilt Q i j| := by
  let a := LowRadial.tilt Q i j
  rcases (tilt_bound hQ i j).eq_or_lt with h|h
  · exact (Complex.abs_arg_le_pi_div_two_iff.mpr
      (turned_nonneg hQ i j ht.le)).trans h.symm.le
  have ha : |a/π| < 1/2 := by rw [abs_div,abs_of_pos pi_pos,div_lt_iff₀ pi_pos];linarith
  obtain ⟨b,hb,hl,hu⟩ := (phase_turn (-(a/π))).add
    (phase_real_mul (a := a/π) (mul_pos ht (Real.exp_pos (Q i-Q j).re)))
    (neg_le_neg (le_abs_self _)) (neg_le_abs _) (neg_abs_le _) (le_abs_self _) (by linarith)
  rw [turned_sum,hb.arg_eq (by linarith) (by linarith),abs_mul,abs_of_pos pi_pos]
  have he := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hl,hu⟩) pi_pos.le
  rwa [abs_div,abs_of_pos pi_pos,mul_div_cancel₀ _ pi_pos.ne'] at he

def bankAngle (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) (t : ℝ) :=
  -(LowRadial.tilt Q i j + (turned Q i j t).arg)/π

theorem bankAngle_pos (hQ : Good Q) (ht : 0 < t) (h : LowRadial.tilt Q i j ≤ 0) :
    0 ≤ bankAngle Q i j t ∧ bankAngle Q i j t ≤ -2*LowRadial.tilt Q i j/π := by
  have he := turned_arg_le (i := i) (j := j) hQ ht
  rw [abs_of_nonpos h, abs_le] at he
  unfold bankAngle
  exact ⟨div_nonneg (by linarith) pi_pos.le,(div_le_div_iff_of_pos_right pi_pos).mpr (by linarith)⟩

theorem bankAngle_neg (hQ : Good Q) (ht : 0 < t) (h : 0 ≤ LowRadial.tilt Q i j) :
    -2*LowRadial.tilt Q i j/π ≤ bankAngle Q i j t ∧ bankAngle Q i j t ≤ 0 := by
  have he := turned_arg_le (i := i) (j := j) hQ ht
  rw [abs_of_nonneg h, abs_le] at he
  unfold bankAngle
  exact ⟨(div_le_div_iff_of_pos_right pi_pos).mpr (by linarith),
    div_nonpos_of_nonpos_of_nonneg (by linarith) pi_pos.le⟩

end Broken
end HeunSpectralTrees.LowContact.Motion
