module

public import HeunSpectralTrees.Main.ChartHeight
public import HeunSpectralTrees.Main.OuterUniqueness
import Mathlib.Tactic.Linarith

/-! # Matching the exterior metric height with the limiting potential -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Filter Topology Bornology Geometry Set Metric
variable {k : ℕ} (A : Operator k) {γ : ℝ → ℂ} {t : ℂ} {P : ℂ → ℂ}

theorem log_height_at_end (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    (hγ : IsShortestRay k (A.Q k) t γ) :
    Tendsto (fun s => Real.log ‖γ s‖ - s) atTop (𝓝 (metricHeight k (A.Q k) t)) := by
  obtain ⟨C,R,_,_,h⟩ := endHeight_bound A.degree_top A.monic t
  have ht := hγ.escape A.pos A.degree_top A.monic hm
  have h₀ := (tendsto_const_nhds (x:=C)).div_atTop ht
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h₀
  filter_upwards [ht.eventually (eventually_gt_atTop R),
    hγ.eventually_height A.pos A.degree_top A.monic hm] with s hs he
  have hh := (h _ hs).2
  rw [Real.dist_eq,← abs_neg,show -(Real.log ‖γ s‖ - s - metricHeight k (A.Q k) t)
    = s + metricHeight k (A.Q k) t - Real.log ‖γ s‖ by ring, ← he.2]
  exact hh

theorem chart_height_end (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    (hγ : IsShortestRay k (A.Q k) t γ) (hp : A.IsOutgoingPrimitive t P) :
    Tendsto (fun s => Real.log ‖γ s‖ - (P (t/γ s)).re - s)
      atTop (𝓝 (metricHeight k (A.Q k) t)) := by
  have ht : Tendsto γ atTop (cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.mp (hγ.escape A.pos A.degree_top A.monic hm)
  have h₁ : Tendsto (fun s => t/γ s) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_const_nhds (x:=t)).mul (tendsto_inv₀_cobounded.comp ht)
  have h₂ := (hp.2 _ (in_outer_ball (by norm_num) zero_ne_one)).continuousAt.tendsto.comp h₁
  have hh := (A.log_height_at_end hm hγ).sub
    (Complex.continuous_re.continuousAt.tendsto.comp h₂)
  rw [hp.1,Complex.zero_re,sub_zero] at hh
  refine hh.congr' (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply]
  ring

theorem radial_height_eq_at (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    (hr : ∀ γ : ℝ → ℂ, IsShortestRay k (A.Q k) t γ → ∀ s, ‖t‖ ≤ ‖γ s‖)
    (he : ∀ γ : ℝ → ℂ, IsShortestRay k (A.Q k) t γ →
      ∀ s : ℝ, 0 < s → A.outgoingPhase t γ s = 1)
    (h : ∃ P : ℂ → ℂ, A.IsOutgoingPrimitive t P)
    (ha : ∀ w ∈ Metric.ball (-1:ℂ) 2, AnalyticAt ℂ (A.outgoing t) w)
    (hc : ∀ w : ℂ, ‖w‖ ≤ 1 → ContinuousAt (dslope (A.outgoing t) 0) w) (ht : t ≠ 0) :
    metricHeight k (A.Q k) t = A.radialHeight t := by
  obtain ⟨P,hp⟩ := h
  obtain ⟨γ,hγ,_⟩ := exists_shortestRay A.pos A.degree_top A.monic hm t
  let f := fun s => Real.log ‖γ s‖ - (P (t/γ s)).re - s
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt f 0 s :=
    A.height_along_ray hm ht hγ hp hs (hr γ hγ s) (he γ hγ s hs)
  have heq (s : ℝ) (hs : 0 < s) : f s = metricHeight k (A.Q k) t := by
    refine tendsto_nhds_unique (f:=f) (l:=atTop) ?_ (A.chart_height_end hm hγ hp)
    refine (tendsto_const_nhds (x:=f s)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (show DifferentiableOn ℝ f (Ioi 0) from fun x hx =>
        (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hs hu
  have h₁ : Tendsto (fun s => t/γ s) (𝓝[>] 0) (𝓝[closedBall (0:ℂ) 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hh := (tendsto_const_nhds (x:=t)).div hγ.tendsto_start ht
      rw [div_self ht] at hh
      exact hh
    refine Eventually.of_forall fun s => ?_
    rw [mem_closedBall,dist_zero_right,norm_div,div_le_iff₀
      ((norm_pos_iff.mpr ht).trans_le (hr γ hγ s)),one_mul]
    exact hr γ hγ s
  have hc₁ := (rayIntegral_continuous hc 1 (by simp)).tendsto.comp h₁
  have h₂ : Tendsto (fun s => (P (t/γ s)).re) (𝓝[>] 0)
      (𝓝 (A.extendedPrimitive t 1).re) := by
    refine (Complex.continuous_re.continuousAt.tendsto.comp hc₁).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hn := norm_pos_iff.mp ((norm_pos_iff.mpr ht).trans_le (hr γ hγ s))
    have hw : t/γ s ∈ ball (-1:ℂ) 2 := in_outer_ball
      (by rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hn),one_mul]; exact hr γ hγ s)
      (fun h => (hγ.regular A.pos A.degree_top hm hs).1 ((div_eq_one_iff_eq hn).mp h).symm)
    exact congrArg Complex.re (A.extendedPrimitive_eq hp ha hw)
  have h₃ : Tendsto f (𝓝[>] 0) (𝓝 (A.radialHeight t)) := by
    rw [← A.extendedPrimitive_at_one hc]
    have hh := ((hγ.tendsto_start.norm.log (norm_ne_zero_iff.mpr ht)).sub h₂).sub
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto id (𝓝[>] 0) (𝓝 (0:ℝ)))
    rw [sub_zero] at hh
    exact hh
  refine tendsto_nhds_unique (l:=𝓝[>] (0:ℝ)) ?_ h₃
  refine (tendsto_const_nhds (x:=metricHeight k (A.Q k) t)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (heq x hx).symm

theorem radial_height_eq (hm : ∀ z, (A.Q k).rootMultiplicity z < k) :
    ∀ᶠ t in cobounded ℂ, metricHeight k (A.Q k) t = A.radialHeight t := by
  filter_upwards [A.exterior_radius hm,A.phase_one hm,A.outgoing_primitive,
    A.outgoing_analytic,A.outgoing_slope_continuous,eventually_ne_cobounded 0]
    with t hr he h ha hc ht
  exact A.radial_height_eq_at hm hr he h ha hc ht

theorem outer (hk : 1 < k) (hm : ∀ z, (A.Q k).rootMultiplicity z < k) :
    ∀ᶠ t in cobounded ℂ, (A.Q k).eval t ≠ 0 ∧ ¬ IsTie k (A.Q k) t ∧
      metricHeight k (A.Q k) t - heightConstant k = exteriorPotential A t := by
  filter_upwards [A.no_outer_tie hk hm,A.radial_height_eq hm,A.radialHeight_exterior]
    with t hu he hh
  exact ⟨hu.1,hu.2,by rw [he,hh]⟩

end HeunSpectralTrees.Operator
