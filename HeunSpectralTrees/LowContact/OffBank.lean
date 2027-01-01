module

public import HeunSpectralTrees.LowContact.TripleInterval

@[expose] public section

/-! # The ordinary deviation away from a tied bank -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i j : Fin (k+1)} {t a : ℝ}

theorem exp_direction (z : ℂ) : Phase (Complex.exp z) (z.im/π) := by
  have he := phase_real_mul (a := z.im/π) (Real.exp_pos z.re)
  rwa [turn_radians,Complex.ofReal_exp,← Complex.exp_add,Complex.re_add_im] at he

theorem bank_deviation (hQ : Good Q) (ht : 0 < t) (ha : |LowRadial.tilt Q i j| < π/2)
    (hn : LowRadial.side Q i j t ≠ 0) :
    bankAngle Q i j t = δ (tips Q j) (t * tips Q i) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp ha
  obtain ⟨hl',hu'⟩ := abs_le.mp (turned_arg_le (i := i) (j := j) hQ ht)
  have hw := turned_ne hn
  let z := ((LowRadial.tilt Q i j:ℂ) * Complex.I) + Complex.log (turned Q i j t)
  have he : z = Complex.log (LowRadial.side Q i j t) := by
    rw [← Complex.log_exp (x := z) (by
      simp only [z,Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,Complex.log_im]; linarith) (by
      simp only [z,Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,Complex.log_im]; linarith)]
    unfold z
    rw [Complex.exp_add,Complex.exp_log hw,turned,← mul_assoc,
      ← Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]
  have he' := congrArg Complex.im he
  simp only [z,Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,Complex.log_im] at he'
  rw [bankAngle,he',side_formula,δ,delta]

def Ahead (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) (a : ℝ) : Prop :=
  0 < a ∧ a < 1 ∧ LowRadial.tilt Q i j = (π-π*a)/2

theorem Ahead.direction (ha : Ahead Q i j a) :
    Phase (tips Q i / tips Q j) (-a) := by
  have he := exp_direction (Q i - Q j)
  rw [Complex.exp_sub,Complex.sub_im] at he
  have hh := ha.2.2
  unfold LowRadial.tilt at hh
  split_ifs at hh
  · have hz : ((Q i).im-(Q j).im)/π = -a := (div_eq_iff pi_pos.ne').mpr (by linarith)
    rwa [hz] at he
  have hz : ((Q i).im-(Q j).im)/π - 2 = -a := by
    rw [sub_eq_iff_eq_add,div_eq_iff pi_pos.ne'];linarith
  rw [← hz]
  exact he.minus_two

theorem Ahead.reverse (ha : Ahead Q i j a) : Phase (tips Q j / tips Q i) a := by
  simpa only [inv_div,neg_neg] using ha.direction.inv

theorem Ahead.ne (ha : Ahead Q i j a) : i ≠ j := by
  intro he
  have hb := ha.direction.im_neg (by linarith [ha.2.1]) (by linarith [ha.1])
  rw [he,div_self (tips_ne _ _),Complex.one_im] at hb
  exact lt_irrefl _ hb

theorem Ahead.small (ha : Ahead Q i j a) : |LowRadial.tilt Q i j| < π/2 := by
  rw [ha.2.2,abs_lt]
  constructor <;> nlinarith [pi_pos,ha.1,ha.2.1]

end Broken
end HeunSpectralTrees.LowContact.Motion
