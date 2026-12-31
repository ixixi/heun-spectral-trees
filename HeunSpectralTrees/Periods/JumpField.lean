module

public import HeunSpectralTrees.Periods.PullTest
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring

/-! # Testing a unit jump on the imaginary axis -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Complex MeasureTheory Filter Selection Set
open scoped Topology

variable {p : ℂ → ℝ}

def rightField (p : ℂ → ℝ) :=
  {z : ℂ | 0 < z.re}.indicator (barTest p)

theorem rightField_integrable (hc : HasCompactSupport p) (hp : ContDiff ℝ 1 p) :
    Integrable (rightField p) volume := by
  have hi : Integrable (barTest p) volume :=
    (integrableOn_iff_integrable_of_support_subset (barTest_support p)).mp
      ((barTest_continuous hp).continuousOn.integrableOn_compact hc)
  exact hi.indicator (measurableSet_lt measurable_const measurable_re)

theorem rightField_re (hc : HasCompactSupport p) (hp : ContDiff ℝ 1 p) :
    (∫ z, rightField p z).re = -∫ y : ℝ, p (↑y*I) := by
  have hi := rightField_integrable hc hp
  have he : (∫ z, (rightField p z).re) = (∫ z, rightField p z).re := integral_re hi
  let q := fun z : ℂ => (rightField p z).re
  have hq : Integrable q volume := hi.re
  have hm := volume_preserving_equiv_real_prod.symm
  have hprod : Integrable (fun v => q (measurableEquivRealProd.symm v))
      ((volume : Measure ℝ).prod volume) :=
    hm.integrable_comp_of_integrable hq
  rw [← he,← hm.integral_comp' q,Measure.volume_eq_prod,integral_prod_symm _ hprod,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hprod.prod_left_ae] with y hy
  let f := fun x : ℝ => (x:ℂ)+y*I
  have hfe (x : ℝ) : measurableEquivRealProd.symm (x,y) = f x := by
    apply Complex.ext <;> simp [f]
  have hq' : (fun x => q (measurableEquivRealProd.symm (x,y))) =
      (Ioi 0).indicator (fun x => fderiv ℝ p (f x) 1) := by
    funext x
    rw [hfe]
    have hx : (f x).re = x := by simp [f]
    simp [q,rightField,indicator,barTest,hx,apply_ite Complex.re]
  rw [hq'] at hy ⊢
  rw [integral_indicator measurableSet_Ioi]
  have hd (x : ℝ) (_ : x ∈ Ici 0) :
      HasDerivAt (fun u => p (f u)) (fderiv ℝ p (f x) 1) x := by
    have hf : HasDerivAt f 1 x := by simpa [f] using ((hasDerivAt_id' x).ofReal_comp.add_const (↑y*I))
    exact (hp.differentiable one_ne_zero (f x)).hasFDerivAt.comp_hasDerivAt x hf
  have ht : Tendsto (fun u => p (f u)) atTop (𝓝 0) := by
    obtain ⟨C,hC⟩ := hc.isCompact.exists_bound_of_continuousOn continuousOn_id
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop C] with u hu
    symm
    by_contra h
    have hv := hC (f u) (subset_tsupport p h)
    apply hu.not_ge
    rw [← show (f u).re = u from by simp [f]]
    exact (re_le_norm _).trans hv
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd
    ((integrable_indicator_iff measurableSet_Ioi).mp hy) ht]
  simp [f]

end HeunSpectralTrees.Periods
