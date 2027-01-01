module

public import HeunSpectralTrees.Finite.HighMass

@[expose] public section

/-! # Sector weights and their lower bounds

Differentiate the difference of the two cumulative quantities. The
estimate on the normalized mass makes this difference increasing.
-/

namespace HeunSpectralTrees.Finite.High.Sectors

open MeasureTheory Filter Topology Set

noncomputable section

variable {k : ℕ} (x : Sectors k) (j : Fin (k+1))

def density (t : ℝ) := x.mass.h t*x.A j t
def cumulative (t : ℝ) := ∫ y in Iic t, x.density j y
def m := (∫ t, x.mass.h t*x.A j t)/((k:ℝ)+1)
def weight (t : ℝ) := x.mass.h t*x.A j t/x.m j
def tail (t : ℝ) := ∫ y in Ioi t, x.weight j y
def weightedTail (w t : ℝ) := w*x.tail j t

theorem u_pos (t : ℝ) : 0 < x.u j t := (x.hA j t).trans (x.A_lt_u j t)

theorem A_cont : Continuous (x.A j) := by
  have hρ : Continuous (x.ρ j) :=
    continuous_iff_continuousAt.mpr fun t => (x.dρ j t).continuousAt
  unfold A
  fun_prop

theorem density_pos (t : ℝ) : 0 < x.density j t := mul_pos (x.mass.hh t) (x.hA j t)

theorem density_cont : Continuous (x.density j) := x.mass.continuous_h.mul (x.A_cont j)

theorem density_int : Integrable (x.density j) := by
  refine x.mass.integrable_h.mono' (x.density_cont j).aestronglyMeasurable ?_
  refine ae_of_all _ fun t => ?_
  rw [Real.norm_of_nonneg (x.density_pos j t).le]
  exact mul_le_of_le_one_right (x.mass.hh t).le (x.hA' j t).le

theorem m_pos : 0 < x.m j :=
  div_pos (integral_pos_of_integrable_nonneg_nonzero (x.density_cont j) (x.density_int j)
    (fun t => (x.density_pos j t).le) (x.density_pos j 0).ne') (by positivity)

theorem weight_int : Integrable (x.weight j) := (x.density_int j).div_const (x.m j)

theorem weight_mass : (∫ t, x.weight j t) = (k:ℝ)+1 := by
  unfold weight
  rw [integral_div]
  apply (div_eq_iff (x.m_pos j).ne').mpr
  exact (mul_div_cancel₀ _ (by positivity : (k:ℝ)+1 ≠ 0)).symm

theorem cumulative_bot : Tendsto (x.cumulative j) atBot (𝓝 0) := tendsto_integral_Iic_zero tendsto_id

theorem dcumulative (t : ℝ) : HasDerivAt (x.cumulative j) (x.density j t) t := by
  have he : x.cumulative j = fun u => (∫ y in (0:ℝ)..u, x.density j y)+x.cumulative j 0 := by
    funext u
    exact sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic
      ((x.density_int j).integrableOn (s := Iic 0)) ((x.density_int j).integrableOn (s := Iic u)))
  rw [he]
  have hc := x.density_cont j
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

theorem H_below (t : ℝ) : x.H t ≤ 1-x.mass.R t/((k:ℝ)+1) := by
  have h : x.H t+x.mass.R t*(1/((k:ℝ)+1)) ≤ 1 := x.mass.D_le t
  rw [← mul_div_assoc,mul_one] at h
  exact le_sub_iff_add_le.mpr h

theorem H_below_mass (t : ℝ) : x.H t ≤ (k:ℝ)+1-x.mass.R t := by
  have hn : (0:ℝ) < (k:ℝ)+1 := by positivity
  have h : x.H t+x.mass.R t/((k:ℝ)+1) ≤ 1 := le_sub_iff_add_le.mp (x.H_below t)
  have h1 := mul_le_mul_of_nonneg_right h hn.le
  rw [add_mul,div_mul_cancel₀ _ hn.ne',one_mul] at h1
  linarith only [h1,mul_nonneg (x.H_pos t).le (Nat.cast_nonneg (α := ℝ) k)]

theorem cumulative_lower (t : ℝ) :
    x.u j t*((k:ℝ)+1-x.mass.R t) ≤ x.cumulative j t := by
  let f := fun y => x.cumulative j y-x.u j y*((k:ℝ)+1-x.mass.R y)
  have hd : ∀ y, HasDerivAt f
      (x.p y * (x.u j y-x.A j y) * ((k:ℝ)+1-x.mass.R y-x.H y)) y := by
    intro y
    have he : HasDerivAt x.mass.R (-(x.p y*x.H y)) y := x.mass.dR y
    have hp : HasDerivAt (x.cumulative j) (x.p y*x.H y*x.A j y) y := x.dcumulative j y
    convert hp.fun_sub ((x.du j y).fun_mul (he.const_sub ((k:ℝ)+1))) using 1
    ring
  have hmono : Monotone f := monotone_of_hasDerivAt_nonneg hd fun y =>
    mul_nonneg (mul_nonneg (x.hp y).le (sub_nonneg.mpr (x.A_lt_u j y).le))
      (sub_nonneg.mpr (x.H_below_mass y))
  have h0 : Tendsto f atBot (𝓝 0) := by
    unfold f
    simpa using (x.cumulative_bot j).sub
      ((x.u_bot j).mul (x.mass.R_bot.const_sub ((k:ℝ)+1)))
  exact sub_nonneg.mp (le_of_tendsto h0 ((eventually_le_atBot t).mono fun _ h => hmono h))

theorem mass_lower (t : ℝ) :
    x.u j t*(1-x.mass.R t/((k:ℝ)+1)) ≤ x.m j := by
  have hn : (0:ℝ) < (k:ℝ)+1 := by positivity
  have hm : x.cumulative j t ≤ ∫ y, x.density j y :=
    setIntegral_le_integral (x.density_int j) (ae_of_all _ fun y => (x.density_pos j y).le)
  unfold m
  rw [le_div_iff₀ hn,mul_assoc,sub_mul,div_mul_cancel₀ _ hn.ne',one_mul]
  exact (x.cumulative_lower j t).trans hm

theorem mass_lower_H (t : ℝ) : x.u j t*x.H t ≤ x.m j :=
  (mul_le_mul_of_nonneg_left (x.H_below t) (x.u_pos j t).le).trans (x.mass_lower j t)

end
end HeunSpectralTrees.Finite.High.Sectors
