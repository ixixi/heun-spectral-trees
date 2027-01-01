module

public import HeunSpectralTrees.Phase.Cap
public import HeunSpectralTrees.Finite.HighConvolution

@[expose] public section

/-! The two upper bounds for the actual masses and their combination. -/

namespace HeunSpectralTrees.Phase
open HeunSpectralTrees.Finite.High
open Real Filter Topology MeasureTheory Set

noncomputable section

variable {k : ℕ} (x : Sectors k) (j : Fin (k+1))

theorem dtail (t : ℝ) : HasDerivAt (x.tail j) (-x.weight j t) t := by
  have he : x.tail j = fun u => x.tail j 0 - ∫ y in (0:ℝ)..u, x.weight j y := by
    funext u
    have h := intervalIntegral.integral_interval_add_Ioi
      ((x.weight_int j).integrableOn (s := Ioi 0)) ((x.weight_int j).integrableOn (s := Ioi u))
    exact eq_sub_of_add_eq (add_comm _ _ |>.trans h)
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right ((x.weight_cont j).intervalIntegrable 0 t)
    (x.weight_cont j).aestronglyMeasurable.stronglyMeasurableAtFilter
    (x.weight_cont j).continuousAt).const_sub _

theorem tail_log (t : ℝ) : x.tail j t ≤ -log (x.ρ j t/x.r j) := by
  have hh : Monotone (fun v => x.tail j v + log (x.ρ j v/x.r j)) := by
    refine monotone_of_hasDerivAt_nonneg (fun v => (dtail x j v).fun_add (dlogZ x j v)) ?_
    intro v
    change (0:ℝ) ≤ -x.weight j v + x.p v*x.A j v/x.u j v
    rw [neg_add_eq_sub,sub_nonneg]
    change x.p v*x.H v*x.A j v/x.m j ≤ _
    rw [div_le_div_iff₀ (x.m_pos j) (x.u_pos j v)]
    linarith only [mul_le_mul_of_nonneg_left (x.mass_lower_H j v)
      (mul_pos (x.hp v) (x.hA j v)).le]
  have htop : Tendsto (x.tail j) atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
  rw [le_neg_iff_add_nonpos_left,add_comm]
  refine ge_of_tendsto htop ((eventually_ge_atTop t).mono fun v hv => (hh hv).trans ?_)
  exact add_le_of_nonpos_right (log_nonpos (div_pos (x.hρ j v) (x.hr j)).le
    ((div_le_one (x.hr j)).mpr (x.hρ' j v).le))

theorem tail_A (t : ℝ) : x.tail j t ≤ x.mass.R t*x.A j t/x.m j := by
  unfold Sectors.tail Sectors.weight Mass.R
  rw [integral_div,← integral_mul_const]
  refine div_le_div_of_nonneg_right ?_ (x.m_pos j).le
  refine integral_mono_ae (x.density_int j).integrableOn
    (x.mass.integrable_h.mul_const (x.A j t)).integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact mul_le_mul_of_nonneg_left ((x.decreasing j) hy).le (x.mass.hh y).le

theorem tail_ratio (t : ℝ) :
    (1-x.mass.R t/((k:ℝ)+1)) * (x.tail j t/x.mass.R t) ≤ x.A j t / x.u j t := by
  rw [← mul_div_assoc,div_le_div_iff₀ (x.mass.hR t) (x.u_pos j t)]
  have h1 := (le_div_iff₀ (x.m_pos j)).mp (tail_A x j t)
  linarith only [h1,mul_le_mul_of_nonneg_left (x.mass_lower j t) (x.tail_ge j t)]

theorem tail_cap (t : ℝ) : x.tail j t/x.mass.R t ≤ capT k (x.u j t) := by
  rw [capT,ite_eq_left (x.u_lt_one j t)]
  refine le_min ((div_le_one (x.mass.hR t)).mpr (x.tail_le j t)) ?_
  have h1 := (tail_ratio x j t).trans
    (div_le_div_of_nonneg_right (cap_A x j t) (x.u_pos j t).le)
  have h2 := div_le_div_of_nonneg_right ((tail_log x j t).trans (cap_log x j t))
    (by positivity : (0:ℝ) ≤ (k:ℝ)+1)
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  have hR := x.mass.hR t
  field_simp
  ring

theorem weighted_cap {w K : ℝ} (hw : w ≤ 1) (t : ℝ) (hp : (k:ℝ)*x.p t ≤ K) :
    x.weightedTail j w t/x.mass.R t ≤ capT k (K * width x j t) := by
  have hk := mul_pos x.hkR (x.hp t)
  refine le_trans (div_le_div_of_nonneg_right (mul_le_of_le_one_left (x.tail_ge j t) hw)
    (x.mass.hR t).le) ((tail_cap x j t).trans (capT_le x.hk0 (x.u_pos j t) ?_))
  calc
    _ = ((k:ℝ)*x.p t)*width x j t := (mul_div_cancel₀ _ hk.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (width_pos x j t).le

end
end HeunSpectralTrees.Phase
