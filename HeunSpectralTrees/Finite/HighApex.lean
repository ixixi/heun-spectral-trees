module

public import HeunSpectralTrees.Finite.HighSweep
public import HeunSpectralTrees.Finite.HighWidth
public import HeunSpectralTrees.Phase.Means

@[expose] public section

/-! # Values of the moving angular average at the apex -/

namespace HeunSpectralTrees.Finite.High

open scoped Real

noncomputable section

theorem average_eq (a : ℝ) : average a = Phase.wave (-(2*π*a)) := Phase.wave_eq a

theorem exp_diff (v : ℝ) :
    Complex.exp (-(v:ℂ)*Complex.I)-Complex.exp ((v:ℂ)*Complex.I) =
      -2*Complex.I*(Real.sin v:ℂ) := by
  rw [← Complex.ofReal_neg,Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,
    Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring

theorem wave_formula {v : ℝ} (hv : v ≠ 0) :
    Phase.wave (-(2*v)) =
      (↑(Real.sin v/v):ℂ)*Complex.exp (-(v:ℂ)*Complex.I) := by
  have hn : Complex.I*(↑(-(2*v)) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hv)))
  have he : Complex.exp (Complex.I*(↑(-(2*v)) : ℂ)) - 1 =
      Complex.exp (-(v:ℂ)*Complex.I)*
      (Complex.exp (-(v:ℂ)*Complex.I)-Complex.exp ((v:ℂ)*Complex.I)) := by
    rw [mul_sub,← Complex.exp_add,← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero]
    congr 2
    push_cast
    ring
  apply mul_left_cancel₀ hn
  rw [Phase.wave_mul,he,exp_diff,Complex.ofReal_div]
  push_cast
  have := Complex.ofReal_ne_zero.mpr hv
  field_simp

variable {k : ℕ}

theorem apex_plus (hk : 5 ≤ k) :
    (↑((k:ℝ)+1):ℂ)*average (1/((k:ℝ)+1)) = (nominal hk).plus := by
  rw [average_eq,show 2*π*(1/((k:ℝ)+1)) = 2*argument k by unfold argument; ring,
    wave_formula (argument_pos k).ne',nominal_plus,Complex.ofReal_neg,← mul_assoc,
    ← Complex.ofReal_mul]
  rfl

theorem apex_minus (hk : 5 ≤ k) :
    (↑((k:ℝ)+1):ℂ)*average (-(1/((k:ℝ)+1))) = (nominal hk).minus := by
  rw [average_eq,show 2*π*(-(1/((k:ℝ)+1))) = 2*(-argument k) by unfold argument; ring,
    wave_formula (neg_ne_zero.mpr (argument_pos k).ne'),Real.sin_neg,neg_div_neg_eq,
    Complex.ofReal_neg,neg_neg,nominal_minus,← mul_assoc,← Complex.ofReal_mul]
  rfl

end
end HeunSpectralTrees.Finite.High
