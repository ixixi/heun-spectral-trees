module

public import HeunSpectralTrees.Periods.SlitChart
public import HeunSpectralTrees.Main.Hull
public import HeunSpectralTrees.Main.Normalize

/-! # Holomorphy of radial periods and their normalization at infinity -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set Complex
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {M : Multiset ℂ}

theorem slit_analytic (k : ℕ) (h : slitChart M t) :
    AnalyticAt ℂ (slitPeriod k M) t := by
  let F := slitDensity k M
  let G := fun a => fderiv ℂ F a (1,0)
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp (slitChart_eventually h)
  have ha (s) (hs : s ∈ closedBall t r) (x) (hx : x ∈ Icc (0:ℝ) 1) :
      AnalyticAt ℂ F (s,(x:ℂ)) := by
    obtain ⟨h₀,h₁⟩ := slit_factor_regular k (hu hs) hx
    exact (analyticAt_fst.mul h₀).inv (mul_ne_zero (hu hs).1 h₁)
  have he : Continuous (fun z : ℂ × ℝ => (z.1,(z.2:ℂ))) := by fun_prop
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [ball_mem_nhds t hr] with s hs
  apply (action_diff_integral (F := fun u (x : ℝ) => F (u,x)) (G := fun u x => G (u,x))
    _ _ _ hs).differentiableAt
  · exact fun z hz => ((ha _ hz.1 _ hz.2).continuousAt.comp (f := fun z : ℂ × ℝ => (z.1,(z.2:ℂ))) (x := z) he.continuousAt).continuousWithinAt
  · exact fun z hz =>
      (((ha _ hz.1 _ hz.2).fderiv.continuousAt.clm_apply continuousAt_const).comp
        (f := fun z : ℂ × ℝ => (z.1,(z.2:ℂ))) (x := z) he.continuousAt).continuousWithinAt
  intro u hu x hx
  have hd : HasDerivAt (fun w : ℂ => (w,(x:ℂ))) (1,0) u :=
    (hasDerivAt_id' u).prodMk (hasDerivAt_const u (x:ℂ))
  exact (ha u hu x hx).differentiableAt.hasFDerivAt.comp_hasDerivAt u hd

theorem slit_limit (A : Operator k) {μ : ProbabilityMeasure ℂ}
    (h : Tendsto A.spectralMeasure atTop (𝓝 μ)) :
    ∀ᶠ t in cobounded ℂ, Selection.cauchy μ t = slitPeriod k (A.Q k).roots t := by
  obtain ⟨R,hR,hu⟩ := Metric.eventually_nhds_iff.mp (rootFactor_product A.pos A.monic)
  filter_upwards [A.limit_cauchy h,exterior_radial_formula A A.pos,eventually_cobounded_le_norm (3/R),
    eventually_ne_cobounded 0] with t hc hr ht hn
  rw [hc.unique hr,slitPeriod,pathMeasure,restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  have he : dist ((1-(x:ℂ)^k)/t) 0 < R := by
    rw [dist_zero_right,norm_div,div_lt_iff₀ (norm_pos_iff.mpr hn)]
    have hx' : ‖(x:ℂ)‖ ≤ 1 := by rw [norm_real,Real.norm_eq_abs,abs_of_pos hx.1]; exact hx.2.le
    apply lt_of_le_of_lt (norm_sub_le _ _)
    rw [norm_one,norm_pow]
    linarith [(div_le_iff₀ hR).mp ht,pow_le_one₀ (n := k) (norm_nonneg _) hx']
  change radialDensity k (A.Q k) t x = slitDensity k (A.Q k).roots (t,x)
  rw [radialDensity,hu he]
  rfl

end HeunSpectralTrees.Periods
