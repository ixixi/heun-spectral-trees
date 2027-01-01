module

public import HeunSpectralTrees.Finite.HighSectorEnds
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! # The positive-real strip profile before changing coordinates -/

namespace HeunSpectralTrees.Finite.High.Strip

open Real Filter Topology MeasureTheory Set

noncomputable section

variable {k : ℕ} {r : ℝ}

def potential (k : ℕ) (t : ℝ) := t-log (1+exp (k*t))/k

def speed (k : ℕ) (r t : ℝ) := r*exp (potential k t)

theorem speed_pos (k : ℕ) (hr : 0 < r) (t : ℝ) : 0 < speed k r t :=
  mul_pos hr (exp_pos _)

theorem potential_neg (hk : 0 < k) (t : ℝ) : potential k t < 0 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  apply sub_neg.mpr
  rw [lt_div_iff₀ hk',mul_comm,Real.lt_log_iff_exp_lt (by positivity)]
  linarith

theorem speed_lt (hk : 0 < k) (hr : 0 < r) (t : ℝ) : speed k r t < r :=
  mul_lt_of_lt_one_right hr (exp_lt_one_iff.mpr (potential_neg hk t))

theorem speed_le_exp (k : ℕ) (hr : 0 < r) (t : ℝ) : speed k r t ≤ r*exp t := by
  apply mul_le_mul_of_nonneg_left _ hr.le
  apply exp_le_exp.mpr
  exact sub_le_self _ (div_nonneg (log_nonneg (le_add_of_nonneg_right (exp_pos _).le))
    (Nat.cast_nonneg _))

theorem speed_power (hk : 0 < k) (hr : 0 < r) (t : ℝ) :
    (speed k r t/r)^k = exp (k*t)/(1+exp (k*t)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [speed,mul_div_cancel_left₀ _ hr.ne',← exp_nat_mul,potential,mul_sub,
    mul_div_cancel₀ _ hk'.ne',exp_sub,exp_log (by positivity)]

theorem potential_derivative (hk : 0 < k) (t : ℝ) :
    HasDerivAt (potential k) (1/(1+exp (k*t))) t := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have he := ((hasDerivAt_id' t).const_mul (k:ℝ)).exp
  have hl := (he.const_add 1).log (by dsimp; positivity)
  convert (hasDerivAt_id' t).fun_sub (hl.div_const (k:ℝ)) using 1
  · rfl
  · have := exp_pos (k*t)
    field_simp
    ring

theorem speed_derivative (hk : 0 < k) (hr : 0 < r) (t : ℝ) :
    HasDerivAt (speed k r) (speed k r t*(1-(speed k r t/r)^k)) t := by
  rw [speed_power hk hr]
  convert (potential_derivative hk t).exp.const_mul r using 1
  · rfl
  · unfold speed
    have := exp_pos (k*t)
    field_simp
    ring

theorem speed_cont (k : ℕ) (r : ℝ) : Continuous (speed k r) := by
  unfold speed potential
  fun_prop (disch := intro t; positivity)

theorem speed_bot (k : ℕ) (hr : 0 < r) : Tendsto (speed k r) atBot (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_exp_atBot.const_mul r : Tendsto (fun t => r*exp t) atBot (𝓝 0))
    (fun t => (speed_pos k hr t).le) (speed_le_exp k hr)

end
end HeunSpectralTrees.Finite.High.Strip
