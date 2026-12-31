module

public import HeunSpectralTrees.Periods.SliceChart
public import HeunSpectralTrees.Periods.EndExp
public import HeunSpectralTrees.Geometry.ActionGerm
import Mathlib.Tactic.Ring

/-! # Agreement of the two terminal primitives with varying marked point -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {Q : ℂ[X]} {P : Marked k × ℂ → ℂ}

theorem normalized_agree (hk : 0 < k) (hQ : Q.Monic) (t : ℂ) :
    ∀ᶠ a in 𝓝 (t,(0:ℂ)), endFactor k Q a.1 a.2 = Geometry.endFactor k Q a.1 a.2 := by
  have hf : AnalyticAt ℂ (fun a : ℂ × ℂ => 1-a.1*a.2) (t,0) :=
    analyticAt_const.sub (analyticAt_fst.mul analyticAt_snd)
  have hu := (rootRegion_near_zero k hQ).self_of_nhds
  have ha : AnalyticAt ℂ (fun a : ℂ × ℂ => endFactor k Q a.1 a.2) (t,0) :=
    (hf.cpow analyticAt_const (by simp [one_mem_slitPlane])).div
      ((rootFactor_analytic (Q := Q) k hu.1).comp (x := (t,(0:ℂ))) (f := Prod.snd) analyticAt_snd) (hu.nonzero hk)
  have hg : AnalyticAt ℂ (fun a : ℂ × ℂ => Q.reverse.eval a.2) (t,0) :=
    analyticAt_snd.aeval_polynomial Q.reverse
  have hb : AnalyticAt ℂ (fun a : ℂ × ℂ => Geometry.endFactor k Q a.1 a.2) (t,0) :=
    (hf.div hg (by simp [eval_zero_reverse hQ])).cpow analyticAt_const
      (by simp [eval_zero_reverse hQ,one_mem_slitPlane])
  have hc := ha.continuousAt.tendsto
  have hd := hb.continuousAt.tendsto
  simp only [endFactor_zero k hQ,Geometry.endFactor_zero k hQ] at hc hd
  apply agree_power hk one_ne_zero hc hd
  filter_upwards with a
  rw [endFactor,Geometry.endFactor,div_pow,rootFactor_pow hk,one_div,
    Complex.cpow_nat_inv_pow _ hk.ne',Complex.cpow_nat_inv_pow _ hk.ne']

theorem normalized_terminal (hk : 0 < k) (h₀ : ∀ q, P (q,0) = 0)
    (hP : ∀ᶠ q in 𝓝 (p,(0:ℂ)), AnalyticAt ℂ P q ∧
      HasDerivAt (fun w ↦ P (q.1,w)) (dslope
        (Geometry.endFactor k (rootPolynomial q.1.1) q.1.2) 0 q.2) q.2) :
    ∀ᶠ w in 𝓝[≠] (0:ℂ), ∀ᶠ s in 𝓝 p.2,
      exp (endAction k (rootPolynomial p.1) w s) = endMap (fun u => P (markSlice p s,u)) w := by
  let Q := rootPolynomial p.1
  have hQ := monic_rootPolynomial p.1
  obtain ⟨r,hr,hp⟩ := product_radius hP
  obtain ⟨d,hd,hu⟩ := product_radius (normalized_agree hk hQ p.2)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_endRegion k hQ p.2),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) (lt_min hr hd))] with w hw he hw'
  change w ≠ 0 at hw
  filter_upwards [hu,(markSlice_at p).eventually hp,closedBall_mem_nhds p.2 zero_lt_one]
    with s hu' hp' hs
  let B := fun u => P (markSlice p s,u)
  have hd' (u : ℂ) (hu : u ∈ ball 0 r) :
      HasDerivAt B (dslope (Geometry.endFactor k Q s) 0 u) u := (hp' u hu).2
  have hB : B 0 = 0 := h₀ _
  have hi : IntervalIntegrable (endRegular k Q w s) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact endRegular_continuous hk he hs
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : dist ((x:ℂ)*w) 0 < min r d := by
    rw [dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hx.2)
      (by rwa [mem_ball,dist_zero_right] at hw')
  have ha (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun u : ℝ => B (u*w)) (dslope (Geometry.endFactor k Q s) 0 (x*w) * w) x :=
    (hd' ((x:ℂ)*w) ((lt_min_iff.mp (h _ hx)).1)).comp x (h := fun u : ℝ => (u:ℂ)*w)
      (by simpa using ((hasDerivAt_id' x).ofReal_comp.mul_const w))
  have hf (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun u : ℝ => B (u*w)) (endRegular k Q w s x) x := by
    apply (ha x (Ioo_subset_Icc_self hx)).congr_deriv
    have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.1.ne') hw
    rw [endRegular,mul_comm,dslope_of_ne _ hn,dslope_of_ne _ hn,
      slope_def_field,slope_def_field,hu' _ (lt_min_iff.mp (h _ (Ioo_subset_Icc_self hx))).2,
      endFactor_zero _ hQ,Geometry.endFactor_zero _ hQ]
  have hc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hf hi
    ((ha _ (left_mem_Icc.mpr zero_le_one)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((ha _ (right_mem_Icc.mpr zero_le_one)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [intervalIntegral.integral_of_le zero_le_one,← restrict_Ioo_eq_restrict_Ioc,
    Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,hB,sub_zero] at hc
  rw [endAction,Complex.exp_add,Complex.exp_log hw,Geometry.endMap,pathMeasure,hc]

end HeunSpectralTrees.Periods
