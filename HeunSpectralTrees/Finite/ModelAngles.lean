module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The angle subtended by the two sides at the tip -/

namespace HeunSpectralTrees.Finite.Model

open Set Complex
open scoped Real

noncomputable section

variable {T z : ℂ} {k : ℕ}

def exponent (k : ℕ) := (k:ℝ)/(k-1:ℝ)

theorem exponent_pos (hk : 2 ≤ k) : 0 < exponent k := by
  have hn : (1:ℝ) < k := by exact_mod_cast (show 1 < k from hk)
  exact div_pos (by positivity) (sub_pos.mpr hn)

theorem aperture (hk : 2 ≤ k) : (π-π/(k:ℝ))*exponent k = π := by
  have hn : (1:ℝ) < k := by exact_mod_cast (show 1 < k from hk)
  have hs := sub_pos.mpr hn
  unfold exponent
  field_simp

theorem arg_pos (h : 0 < T.im) : 0 < T.arg := by
  apply lt_of_le_of_ne (arg_nonneg_iff.mpr h.le)
  intro he
  exact h.ne' (arg_eq_zero_iff.mp he.symm).2

theorem mul_height (T z : ℂ) :
    (T*z).im = ‖T‖*‖z‖*Real.sin (T.arg+z.arg) := by
  rw [mul_im,← norm_mul_cos_arg T,← norm_mul_cos_arg z,
    ← norm_mul_sin_arg T,← norm_mul_sin_arg z,Real.sin_add]
  ring

theorem cone_iff (ht : 0 < T.im) (hz : 0 ≤ z.im) :
    0 ≤ (T*z).im ↔ z.arg ≤ π-T.arg := by
  have hl := arg_pos ht
  have hu := arg_lt_pi_iff.mpr (Or.inr ht.ne')
  have hq := arg_nonneg_iff.mpr hz
  rw [mul_height]
  constructor
  · intro h
    by_contra! he
    have hn : z ≠ 0 := fun e => by rw [e,arg_zero] at he; linarith
    have hm : T ≠ 0 := fun e => ht.ne' (by rw [e,zero_im])
    have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < T.arg+z.arg-π by linarith)
      (by linarith [arg_le_pi z])
    rw [Real.sin_sub_pi] at hs
    exact (mul_neg_of_pos_of_neg (mul_pos (norm_pos_iff.mpr hm) (norm_pos_iff.mpr hn))
      (neg_pos.mp hs)).not_ge h
  intro h
  exact mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith) (by linarith))

theorem cone_lt (ht : 0 < T.im) (hz : 0 ≤ z.im) (hp : 0 < (T*z).im) :
    z.arg < π-T.arg := by
  refine lt_of_le_of_ne ((cone_iff ht hz).mp hp.le) ?_
  intro e
  rw [mul_height,show T.arg+z.arg = π by linarith,Real.sin_pi,mul_zero] at hp
  exact lt_irrefl _ hp

theorem real_power_arg {b : ℝ} (hb : 0 < b) (hz : 0 ≤ z.im) (hw : z.arg*b ≤ π) :
    (z^(b:ℂ)).arg = z.arg*b := by
  by_cases hn : z = 0
  · rw [hn,zero_cpow (ofReal_ne_zero.mpr hb.ne'),arg_zero,zero_mul]
  rw [cpow_def_of_ne_zero hn,arg_exp,mul_im,ofReal_re,ofReal_im,
      mul_zero,zero_add,log_im,toIocMod_eq_self]
  have := mul_nonneg (arg_nonneg_iff.mpr hz) hb.le
  constructor <;> linarith [Real.pi_pos]

theorem real_power_inv {b : ℝ} (hb : 0 < b) (hz : 0 ≤ z.im) (hw : z.arg*b ≤ π) :
    (z^(b:ℂ))^((b⁻¹:ℝ):ℂ) = z := by
  have hh : (log z*(b:ℂ)).im = z.arg*b := by simp [log_im]
  have hl := (neg_lt_zero.mpr Real.pi_pos).trans_le
    (mul_nonneg (arg_nonneg_iff.mpr hz) hb.le)
  rw [← cpow_mul _ (hh.symm ▸ hl) (hh.symm ▸ hw),← ofReal_mul,mul_inv_cancel₀ hb.ne',
    ofReal_one,cpow_one]

end
end HeunSpectralTrees.Finite.Model
