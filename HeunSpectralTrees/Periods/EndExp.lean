module

public import HeunSpectralTrees.Periods.Terminal
public import HeunSpectralTrees.Geometry.Terminal
import Mathlib.Tactic.Ring

/-! # The exponential of the terminal action fixes both the phase and height -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {t w : ℂ} {Q : ℂ[X]} {γ : ℝ → ℂ}

theorem end_regular_primitive (hk : 0 < k) (hQ : Q.Monic) {P : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (h₀ : P 0 = 0) (hp : ∀ u ∈ ball (0:ℂ) r, HasDerivAt P
      (dslope (Geometry.endFactor k Q t) 0 u) u) :
    ∀ᶠ w in 𝓝[≠] (0:ℂ), Complex.exp (endAction k Q w t) = Geometry.endMap P w := by
  obtain ⟨d,hd,hu⟩ := Metric.eventually_nhds_iff.mp (end_agree hk hQ t)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_endRegion k hQ t),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) (lt_min hr hd))] with w hw he hw'
  change w ≠ 0 at hw
  have hi : IntervalIntegrable (endRegular k Q w t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact endRegular_continuous hk he (mem_closedBall_self zero_le_one)
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : dist ((x:ℂ)*w) 0 < min r d := by
    rw [dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hx.2)
      (by rwa [mem_ball,dist_zero_right] at hw')
  have ha (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun u : ℝ => P (u*w)) (dslope (Geometry.endFactor k Q t) 0 (x*w) * w) x :=
    (hp _ (lt_min_iff.mp (h _ hx)).1).comp x
      (by simpa using ((hasDerivAt_id' x).ofReal_comp.mul_const w))
  have hf (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun u : ℝ => P (u*w)) (endRegular k Q w t x) x := by
    apply (ha x (Ioo_subset_Icc_self hx)).congr_deriv
    have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.1.ne') hw
    rw [endRegular,mul_comm,dslope_of_ne _ hn,dslope_of_ne _ hn,
      slope_def_field,slope_def_field,@hu _ (lt_min_iff.mp (h _ (Ioo_subset_Icc_self hx))).2,
      endFactor_zero _ hQ,Geometry.endFactor_zero _ hQ]
  have hc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hf hi
    ((ha _ (left_mem_Icc.mpr zero_le_one)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((ha _ (right_mem_Icc.mpr zero_le_one)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [intervalIntegral.integral_of_le zero_le_one,← restrict_Ioo_eq_restrict_Ioc,
    Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,h₀,sub_zero] at hc
  rw [endAction,Complex.exp_add,Complex.exp_log hw,Geometry.endMap,pathMeasure,hc]

theorem ray_end_exp (hγ : Geometry.IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    ∀ᶠ (s : ℝ) in atTop, Complex.exp (-((s:ℂ)+endAction k Q (γ s)⁻¹ t)) =
      Geometry.terminalCoefficient γ := by
  obtain ⟨r,P,hr,h₀,hp⟩ := Geometry.normalized_primitive k hQ t
  have ha : AnalyticAt ℂ P 0 := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (Eventually.mono (ball_mem_nhds _ hr) fun _ hw => (hp _ hw).differentiableAt)
  have h := (hγ.terminal_formula hk hd hQ hm (ball_mem_nhds _ hr) h₀ ha
    (fun u hu => Geometry.endMap_deriv hQ (hp u hu))).2.2
  have hw : Tendsto (fun s => (γ s)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_inv₀_cobounded'.comp (tendsto_norm_atTop_iff_cobounded.mp (hγ.escape hk hd hQ hm))
  filter_upwards [h,hw.eventually (end_regular_primitive hk hQ hr h₀ hp)] with s hs hs'
  rw [Complex.exp_neg,Complex.exp_add,← Complex.ofReal_exp,hs',hs,inv_inv]

end HeunSpectralTrees.Periods
