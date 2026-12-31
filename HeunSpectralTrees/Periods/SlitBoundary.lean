module

public import HeunSpectralTrees.Periods.SlitRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Integration by parts for the finite part of the radial action -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set Complex
open scoped Topology

variable {k : ℕ} {t : ℂ} {M : Multiset ℂ} {x : ℝ}

theorem slitBoundary_derivative (hk : 0 < k) (h : slitChart M t) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun x : ℝ => (x:ℂ)/t * slitBranch k M ((1-(x:ℂ)^k)/t))
      (slitDensity k M (t,x) + slitChange k M t x) x := by
  have hd := (slitBranch_analytic k h hx).differentiableAt.hasDerivAt.comp (x:ℂ)
    ((((hasDerivAt_id' (x:ℂ)).fun_pow k).const_sub 1).div_const t)
  have hu := ((hasDerivAt_id' (x:ℂ)).div_const t).fun_mul hd
  apply hu.comp_ofReal.congr_deriv
  have hxk : (x:ℂ)^(k-1)*x = (x:ℂ)^k := by rw [← pow_succ,Nat.sub_add_cancel hk]
  have he : slitDensity k M (t,x) = 1/t * slitBranch k M ((1-(x:ℂ)^k)/t) := by
    rw [slitDensity,mul_inv,one_div]
    rfl
  rw [he,slitChange]
  dsimp only [Function.comp_apply]
  rw [← hxk]
  ring

theorem slit_continuity (k : ℕ) (h : slitChart M t) (hx : x ∈ Icc (0:ℝ) 1) :
    ContinuousAt (Function.uncurry (slitRegular k M)) (t,x) ∧
    ContinuousAt (Function.uncurry (slitChange k M)) (t,x) := by
  have ha := slitBranch_analytic k h hx
  have hg : ContinuousAt (dslope (slitBranch k M) 0) ((1-(x:ℂ)^k)/t) := by
    by_cases e : (1-(x:ℂ)^k)/t = 0
    · rw [e] at ha ⊢
      exact continuousAt_dslope_same.mpr ha.differentiableAt
    rw [continuousAt_dslope_of_ne e]
    exact ha.continuousAt
  have hd : ContinuousAt (fun a : ℂ × ℝ => (1-(a.2:ℂ)^k)/a.1) (t,x) :=
    (continuousAt_const.sub ((continuous_ofReal.comp continuous_snd).continuousAt.pow k)).div
      continuousAt_fst h.1
  exact ⟨(continuousAt_const.mul ((continuous_ofReal.comp continuous_snd).continuousAt.pow k)
    |>.div continuousAt_fst h.1).mul (hg.comp' (f := fun a : ℂ × ℝ => (1-(a.2:ℂ)^k)/a.1) (x := (t,x)) hd),
    (continuousAt_const.mul ((continuous_ofReal.comp continuous_snd).continuousAt.pow k)
    |>.div (continuousAt_fst.pow 2) (pow_ne_zero _ h.1)).mul (ha.deriv.continuousAt.comp' (f := fun a : ℂ × ℝ => (1-(a.2:ℂ)^k)/a.1) (x := (t,x)) hd)⟩

theorem slitBoundary (hk : 0 < k) (h : slitChart M t) :
    slitPeriod k M t + (∫ x, slitChange k M t x ∂pathMeasure) = 1/t := by
  have hg : ContinuousOn (slitChange k M t) (Icc (0:ℝ) 1) :=
    fun x hx => ((slit_continuity k h hx).2.comp' (f := fun x => (t,x))
      (by fun_prop : ContinuousAt _ x)).continuousWithinAt
  have hf : ContinuousOn (fun x : ℝ => slitDensity k M (t,x)) (Icc (0:ℝ) 1) := by
    intro x hx
    obtain ⟨ha,hn⟩ := slit_factor_regular k h hx
    have hd : AnalyticAt ℂ (slitDensity k M) (t,(x:ℂ)) :=
      (analyticAt_fst.mul ha).inv (mul_ne_zero h.1 hn)
    exact (hd.continuousAt.comp' (f := fun x : ℝ => (t,(x:ℂ)))
      (by fun_prop : ContinuousAt _ x)).continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => (x:ℂ)/t * slitBranch k M ((1-(x:ℂ)^k)/t)) (a := 0) (b := 1)
    (f' := fun x => slitDensity k M (t,x) + slitChange k M t x)
    (by rw [uIcc_of_le zero_le_one]; exact fun _ hx => slitBoundary_derivative hk h hx)
    ((hf.add hg).intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one,← restrict_Ioo_eq_restrict_Ioc,
    integral_add ((hf.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
      ((hg.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)] at hi
  simpa [slitPeriod,pathMeasure,slitBranch_zero] using hi

end HeunSpectralTrees.Periods
