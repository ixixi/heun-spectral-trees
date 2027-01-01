module

public import HeunSpectralTrees.Finite.HighFinal

@[expose] public section

/-! # The two square roots in the mean and first modes -/

namespace HeunSpectralTrees.Finite.High

theorem mean_scale {A E : ℝ} (ha : 0 ≤ A) (he : 0 ≤ E) :
    Real.sqrt (8/13*A+64/39*E) ≤ 785/1000*Real.sqrt (A+8/3*E) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith only [ha,he]

theorem mix_modes {A E L M : ℝ} (ha : 0 ≤ A) (he : 0 ≤ E) (hl : 0 ≤ L) (hm : 0 ≤ M) :
    L*Real.sqrt (A+E/2)+785/1000*M*Real.sqrt (A+8/3*E) ≤
      max (L+785/1000*M) (2/3*L+1092/1000*M)*Real.sqrt (A+3/2*E) := by
  let u := 785/1000*M
  let t := max (L+785/1000*M) (2/3*L+1092/1000*M)
  have hu : 0 ≤ u := by unfold u; positivity
  have ht : L+u ≤ t := le_max_left _ _
  have ht' : 2/3*L+1092/1000*M ≤ t := le_max_right _ _
  have ht₀ : 0 ≤ t := (add_nonneg hl hu).trans ht
  have hc : 0 ≤ (L+u+(2/3)*(L/2+8/3*u))/2 := by positivity
  have hc' : (L+u+(2/3)*(L/2+8/3*u))/2 ≤ t := by
    unfold u
    linarith only [ht',hm]
  have he' : (L+u)*(L/2+8/3*u) ≤ t^2*(3/2) := by
    linarith only [sq_nonneg (L+u-2/3*(L/2+8/3*u)),pow_le_pow_left₀ hc hc' 2]
  have ha' := pow_le_pow_left₀ (add_nonneg hl hu) ht 2
  let x := Real.sqrt (A+E/2)
  let y := Real.sqrt (A+8/3*E)
  have hs : (L*x+u*y)^2 ≤ (L+u)*(L*x^2+u*y^2) := by
    linarith only [mul_nonneg (mul_nonneg hl hu) (sq_nonneg (x-y))]
  change L*x+u*y ≤ t*Real.sqrt (A+3/2*E)
  apply le_of_sq_le_sq _ (by positivity)
  refine hs.trans ?_
  unfold x y
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he' he,mul_le_mul_of_nonneg_right ha' ha]

theorem Datum.L_nonneg (x : Datum) : 0 ≤ x.L := mul_nonneg
  (mul_nonneg (by unfold hatπ; norm_num) x.bounds.hb) x.U_pos.le

theorem Datum.M_nonneg (x : Datum) : 0 ≤ x.M := mul_nonneg
  (mul_nonneg (by unfold C; norm_num) (sub_nonneg.mpr x.bounds.hu')) x.bounds.ht.le

theorem Datum.root_control (x : Datum) {A E : ℝ} (ha : 0 ≤ A) (he : 0 ≤ E) :
    x.L*Real.sqrt (A+E/2)+x.M*Real.sqrt (8/13*A+64/39*E) ≤
      x.Lstar*Real.sqrt (A+3/2*E) := by
  unfold Lstar
  linarith only [mix_modes ha he x.L_nonneg x.M_nonneg,
    mul_le_mul_of_nonneg_left (mean_scale ha he) x.M_nonneg]

end HeunSpectralTrees.Finite.High
