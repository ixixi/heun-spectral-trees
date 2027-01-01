module

public import HeunSpectralTrees.Phase.Profile
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! The extra comparison with the logarithmic cap for order five and total tail at least one. -/

namespace HeunSpectralTrees.Phase.Cells

noncomputable section

def largeT : ℕ → ℕ
  | 0 => 1275
  | 1 => 1637
  | 2 => 3312
  | 3 => 7682
  | 4 => 16105
  | 5 => 31011
  | 6 => 36132
  | 7 => 56010
  | 8 => 97548
  | 9 => 100261
  | 10 => 171270
  | 11 => 353221
  | _ => 1000000

def LogCap (i : ℕ) : Prop := ∀ w r : ℝ,
  0 < w → w ≤ 6*right i → r ≤ 1 → r ≤ capL 5 w → r ≤ mass largeT i

theorem log_cell {i : ℕ} {v : ℝ} (hw : 0 < 6*right i) (hw' : 6*right i < 1)
    (hv : 0 < v) (hv' : v < 1)
    (hp : 1 ≤ v*exp6 (5*(1/(6*right i)-1))) (ht : major v/5 ≤ mass largeT i) :
    LogCap i := by
  intro w r h₀ h₁ _ hr
  have he := exp6_le (mul_nonneg (by norm_num : (0:ℝ) ≤ 5)
    (sub_nonneg.mpr ((one_lt_div hw).mpr hw').le))
  have hv₀ : capV 5 (6*right i) ≤ v := by
    rw [capV,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
    rw [Nat.cast_ofNat]
    exact hp.trans (mul_le_mul_of_nonneg_left he hv.le)
  refine (hr.trans (capL_le (by decide) h₀ h₁ hw')).trans (le_trans ?_ ht)
  rw [capL,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right ((neg_le_neg
    (Real.log_le_log (sub_pos.mpr hv') (sub_le_sub_left hv₀ 1))).trans (major_log hv.le hv'))
    (by norm_num)

set_option maxHeartbeats 2200000 in
theorem log_caps {i : ℕ} (h : i < 16) : LogCap i := by
  rcases lt_or_ge i 12 with hm|hm
  · interval_cases i
    · apply log_cell (v := 6354/1000000) <;> norm_num [largeT,hi,right,mass,exp6,major]
    · apply log_cell (v := 8151/1000000) <;> norm_num [largeT,hi,right,mass,exp6,major]
    · apply log_cell (v := 16422/1000000) <;> norm_num [largeT,hi,right,mass,exp6,major]
    · apply log_cell (v := 37679/1000000) <;> norm_num [largeT,hi,right,mass,exp6,major]
    · apply log_cell (v := 77366/1000000) <;> norm_num [largeT,hi,right,mass,exp6,major]
    · apply log_cell (v := 143628/1000000) <;> norm_num [largeT,hi,right,mass,exp6,major]
    · apply log_cell (v := 165278/1000000) <;> norm_num [largeT,hi,right,mass,exp6,major]
    · apply log_cell (v := 244240/1000000) <;> norm_num [largeT,hi,right,mass,exp6,major]
    · apply log_cell (v := 385846/1000000) <;> norm_num [largeT,hi,right,mass,exp6,major]
    · apply log_cell (v := 394103/1000000) <;> norm_num [largeT,hi,right,mass,exp6,major]
    · apply log_cell (v := 573755/1000000) <;> norm_num [largeT,hi,right,mass,exp6,major]
    · apply log_cell (v := 811937/1000000) <;> norm_num [largeT,hi,right,mass,exp6,major]
  · intro w r _ _ h₁ _
    have he : mass largeT i = 1 := by interval_cases i <;> norm_num [largeT,mass]
    rwa [he]

theorem log_limit : Limit true largeT 818 := by unfold Limit; decide +kernel

open HeunSpectralTrees.Finite.High

theorem log_mass (x : Sectors 5) (j : Fin 6) (t : ℝ) (hR : 1 ≤ x.mass.R t)
    {w : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1)
    {i : ℕ} (hi : InCell i (width x j t)) :
    x.weightedTail j w t / x.mass.R t ≤ mass largeT i := by
  have hp : (5:ℝ)*x.p t ≤ 6 := by
    have he := x.p_le t
    norm_num [P] at he
    linarith
  have hue : x.u j t ≤ 6*right i := by
    calc
      _ = (5:ℝ)*x.p t*width x j t := by
        unfold width
        rw [Nat.cast_ofNat,mul_div_cancel₀ _ (mul_pos (by norm_num) (x.hp t)).ne']
      _ ≤ _ := mul_le_mul hp hi.2.2 (width_pos x j t).le (by norm_num)
  have hr := ratio_range x j t hw
  refine log_caps hi.1 _ _ (x.u_pos j t) hue hr.2 ?_
  have h₀ := (x.weighted_bounds j hw.1 hw.2 t).1
  exact (div_le_self h₀ hR).trans ((mul_le_of_le_one_left (x.tail_ge j t) hw.2).trans
    ((tail_log x j t).trans (cap_log x j t)))

end
end HeunSpectralTrees.Phase.Cells
