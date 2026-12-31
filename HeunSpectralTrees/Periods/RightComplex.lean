module

public import HeunSpectralTrees.Periods.UnitJump

/-! # Integration of the full complex derivative over a half plane -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Complex MeasureTheory Filter Selection Set
open scoped Topology

variable {f : ℂ → ℂ}

def rightDerivative (f : ℂ → ℂ) (w : ℂ) :=
  {z : ℂ | 0 < z.re}.indicator (fun z => fderiv ℝ f z w)

theorem rightDerivative_integrable (hc : HasCompactSupport f) (hp : ContDiff ℝ 1 f) (w : ℂ) :
    Integrable (rightDerivative f w) volume := by
  have hv : Function.support (fun z => fderiv ℝ f z w) ⊆ tsupport f :=
    (subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ (f := f) w)
  have hc' : Continuous (fun z => fderiv ℝ f z w) :=
    (hp.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : Integrable (fun z => fderiv ℝ f z w) volume :=
    (integrableOn_iff_integrable_of_support_subset hv).mp (hc'.continuousOn.integrableOn_compact hc)
  exact hi.indicator (measurableSet_lt measurable_const measurable_re)

theorem rightDerivative_one (hc : HasCompactSupport f) (hp : ContDiff ℝ 1 f) :
    (∫ z, rightDerivative f 1 z) = -∫ y : ℝ, f (↑y*I) := by
  have hm := volume_preserving_equiv_real_prod.symm
  have hprod : Integrable (fun v => rightDerivative f 1 (measurableEquivRealProd.symm v))
      ((volume : Measure ℝ).prod volume) :=
    hm.integrable_comp_of_integrable (rightDerivative_integrable hc hp 1)
  rw [← hm.integral_comp' (rightDerivative f 1),Measure.volume_eq_prod,integral_prod_symm _ hprod,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hprod.prod_left_ae] with y hy
  let g := fun x : ℝ => (x:ℂ)+y*I
  have hq : (fun x => rightDerivative f 1 (measurableEquivRealProd.symm (x,y))) =
      (Ioi 0).indicator (fun x => fderiv ℝ f (g x) 1) := by
    funext x
    rw [show measurableEquivRealProd.symm (x,y) = g x by apply Complex.ext <;> simp [g]]
    have hx : (g x).re = x := by simp [g]
    simp [rightDerivative,indicator,hx]
  rw [hq] at hy ⊢
  rw [integral_indicator measurableSet_Ioi]
  have hd (x : ℝ) (_ : x ∈ Ici 0) :
      HasDerivAt (fun u => f (g u)) (fderiv ℝ f (g x) 1) x := by
    have hf : HasDerivAt g 1 x := by simpa [g] using ((hasDerivAt_id' x).ofReal_comp.add_const (↑y*I))
    exact (hp.differentiable one_ne_zero (g x)).hasFDerivAt.comp_hasDerivAt x hf
  have ht : Tendsto (fun u => f (g u)) atTop (𝓝 0) := by
    obtain ⟨C,hC⟩ := hc.isCompact.exists_bound_of_continuousOn continuousOn_id
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop C] with u hu
    symm
    by_contra h
    have hv := hC (g u) (subset_tsupport f h)
    apply hu.not_ge
    rw [← show (g u).re = u from by simp [g]]
    exact (re_le_norm _).trans hv
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd
    ((integrable_indicator_iff measurableSet_Ioi).mp hy) ht]
  simp [g]

theorem rightDerivative_I (hc : HasCompactSupport f) (hp : ContDiff ℝ 1 f) :
    (∫ z, rightDerivative f I z) = 0 := by
  have hm := volume_preserving_equiv_real_prod.symm
  have hprod : Integrable (fun v => rightDerivative f I (measurableEquivRealProd.symm v))
      ((volume : Measure ℝ).prod volume) :=
    hm.integrable_comp_of_integrable (rightDerivative_integrable hc hp I)
  have hprod' : Integrable (fun v => f (measurableEquivRealProd.symm v))
      ((volume : Measure ℝ).prod volume) :=
    hm.integrable_comp_of_integrable (hp.continuous.integrable_of_hasCompactSupport hc)
  rw [← hm.integral_comp' (rightDerivative f I),Measure.volume_eq_prod,integral_prod _ hprod]
  apply integral_eq_zero_of_ae
  filter_upwards [hprod.prod_right_ae,hprod'.prod_right_ae] with x hx hx'
  let g := fun y : ℝ => (x:ℂ)+y*I
  have he (y : ℝ) : measurableEquivRealProd.symm (x,y) = g y := by
    apply Complex.ext <;> simp [g]
  by_cases h : 0 < x
  · have hq : (fun y => rightDerivative f I (measurableEquivRealProd.symm (x,y))) =
        fun y => fderiv ℝ f (g y) I := by
      funext y
      rw [he,rightDerivative,indicator_of_mem (by simp [g,h] : g y ∈ {z : ℂ | 0 < z.re})]
    rw [hq] at hx ⊢
    simp only [he] at hx'
    apply integral_eq_zero_of_hasDerivAt_of_integrable _ hx hx'
    intro y
    have hf : HasDerivAt g I y := by
      simpa only [g,ofReal_one,one_mul] using
        (((hasDerivAt_id' y).ofReal_comp.mul_const I).const_add (x:ℂ))
    exact (hp.differentiable one_ne_zero (g y)).hasFDerivAt.comp_hasDerivAt y hf
  · simp [he,g,rightDerivative,indicator,h]

theorem right_barDiff (hc : HasCompactSupport f) (hp : ContDiff ℝ 1 f) :
    (∫ z, {u : ℂ | 0 < u.re}.indicator (fun u => barDiff f u 1) z) =
      -∫ y : ℝ, f (↑y*I) := by
  have he (z : ℂ) : {u : ℂ | 0 < u.re}.indicator (fun u => barDiff f u 1) z =
      rightDerivative f 1 z + I*rightDerivative f I z := by
    by_cases hz : 0 < z.re <;> simp [rightDerivative,indicator,barDiff,hz]
  simp_rw [he]
  rw [integral_add (rightDerivative_integrable hc hp 1)
      ((rightDerivative_integrable hc hp I).const_mul I),integral_const_mul,
    rightDerivative_I hc hp,mul_zero,add_zero,rightDerivative_one hc hp]

end HeunSpectralTrees.Periods
