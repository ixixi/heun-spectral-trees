module

public import HeunSpectralTrees.Spatial.Paired

@[expose] public section

/-! # Zero angular width and the boundary of the two-interval domain -/

namespace HeunSpectralTrees.Spatial

open Real Set Phase Filter Topology

noncomputable section

theorem slope_nonpos {x : ℝ} (hx : x ∈ Icc 0 1) : meanD x ≤ 0 := by
  rw [← (meanDeriv x).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one _ hx)]
  exact mean_anti.derivWithin_nonpos

theorem mean_zero : mean 0 = 2 := by
  have h := weight_int 0 2
  rw [mean_int]
  simpa only [turnK,kernel,zero_mul,mul_zero,Real.cos_zero,Real.sin_zero,
    sub_self,add_zero,sub_zero,pow_zero,mul_one] using
    h.trans (show 2*(2:ℝ)*(1/((↑(0:ℕ):ℝ)+1)-1/((↑(0:ℕ):ℝ)+2)) = 2 by norm_num)

theorem wave_cont : Continuous wave := by
  unfold wave
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t : ℝ => Complex.exp (Complex.I * x * t))
    (by unfold Function.uncurry; fun_prop) 0 1

theorem unit_mode_le (x y : ℝ) (n : ℕ) : ‖mode x y 1 1 n‖ ≤ 8 * coeff n := by
  have h (m : ℝ) : ‖response x y 1 1 m‖^2 ≤ 4 := by
    have h' : ‖response x y 1 1 m‖ ≤ 2 := by
      simp only [response,Complex.ofReal_one,one_mul]
      exact (norm_sub_le _ _).trans (by linarith [wave_unit (-m*(2*π*x)),wave_unit (m*(2*π*y))])
    nlinarith [norm_nonneg (response x y 1 1 m)]
  have hi := (coeff_pos n).le
  rw [Real.norm_of_nonneg (show 0 ≤ mode x y 1 1 n from
    mul_nonneg hi (add_nonneg (sq_nonneg _) (sq_nonneg _))),mode,mul_comm (8:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith [h (-((n:ℝ)+1)),h ((n:ℝ)+2)]) hi

def across (s t : ℝ) := ∑' n, mode (s*(1-t)) (s*t) 1 1 n

theorem across_cont (s : ℝ) : Continuous (across s) := by
  have hc (n : ℕ) : Continuous (fun t => mode (s*(1-t)) (s*t) 1 1 n) := by
    have hw := wave_cont
    unfold mode response
    fun_prop
  exact continuous_tsum hc (coeff_sum.summable.mul_left 8) (fun n t => unit_mode_le _ _ n)

theorem across_eq {s t : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (ht : t ∈ Ioo 0 1) :
    across s t = distanceSq (s*(1-t)) (s*t) := by
  have h := mode_sum 1 1 (mul_pos hs (sub_pos.mpr ht.2)) (mul_pos hs ht.1)
    (by linarith only [hs'])
  simpa only [across,magnitude,pair,sub_self,zero_mul,one_mul,zero_add] using h.tsum_eq

theorem zero_width {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    across s 0 = 2 - mean s - s * meanD s := by
  have hd : HasDerivAt (fun t => mean (s*(1-t))) (-s * meanD s) 0 := by
    have hc := (meanDeriv (s*(1-0))).comp 0 (((hasDerivAt_id' (0:ℝ)).const_sub 1).const_mul s)
    simpa only [sub_zero,mul_one,mul_neg,neg_mul,mul_comm] using! hc
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₁ := hd.tendsto_slope_zero_right
  have h₂ := ((mean_continuous.continuousAt.tendsto.comp
    (ht.const_mul s)).sub_const (mean s)).div (ht.const_sub 1) (by norm_num)
  have he := h₁.add h₂
  simp only [zero_add,sub_zero,mul_one,mul_zero,mean_zero,div_one,Function.comp_def,
    smul_eq_mul,Pi.div_apply] at he
  rw [show 2-mean s-s*meanD s = -s*meanD s+(2-mean s) by ring]
  refine tendsto_nhds_unique ((across_cont s).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds) (he.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [across_eq hs hs' ht,distanceSq,show s*(1-t)+s*t=s by ring]
  have h := ht.1
  have h' := sub_pos.mpr ht.2
  field_simp

theorem zero_width_bound {s : ℝ} (hs : s ∈ Icc 0 1) :
    across s 0 ≤ pairBound := by
  rcases hs.1.eq_or_lt with h|h
  · subst s
    norm_num [across,mode,response,pairBound]
  refine le_of_tendsto ((across_cont s).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [across_eq h hs.2 ht]
  exact distance_bound (mul_pos h (sub_pos.mpr ht.2)) (mul_pos h ht.1) (by linarith [hs.2])

end
end HeunSpectralTrees.Spatial
