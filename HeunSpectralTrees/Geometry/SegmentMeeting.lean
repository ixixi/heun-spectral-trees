module

public import HeunSpectralTrees.Geometry.SegmentLine
public import HeunSpectralTrees.Geometry.InnerReflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite minimizer cannot touch the reflection axis before a nonreal endpoint -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {Q : Polynomial ℂ} {D s : ℝ} {t : ℂ} {γ δ : ℝ → ℂ}

theorem IsGeodesicSegment.agree_near (hγ : IsGeodesicSegment k Q t D γ) (hδ : IsGeodesicSegment k Q t D δ)
    (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : s ∈ Ioo 0 D) (he : γ s = δ s) :
    γ =ᶠ[𝓝 s] δ := by
  obtain ⟨ht,hq⟩ := hγ.regular hk hQ hm hs
  obtain ⟨P,_,hP⟩ := regular_coordinate hk ht hq
  have hF := hP.mono (fun _ h => h.1)
  have hF' := hF
  rw [he] at hF'
  obtain ⟨v,hv,hline⟩ := hγ.local_line hk hQ hm hs hF
  obtain ⟨w,hw,hline'⟩ := hδ.local_line hk hQ hm hs hF'
  have hc : Continuous (fun r : ℝ => (γ (s-r),δ (s+r))) :=
    (hγ.2.1.comp (continuous_const.sub continuous_id)).prodMk
      (hδ.2.1.comp (continuous_const.add continuous_id))
  have hpair : Tendsto (fun r => (γ (s-r),δ (s+r))) (𝓝[>] 0) (𝓝 (γ s,γ s)) := by
    simpa only [sub_zero,add_zero,he] using
      (hc.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  have h₁ : Tendsto (fun r : ℝ => s-r) (𝓝[>] 0) (𝓝 s) := by
    simpa only [sub_zero] using
      ((continuous_const.sub continuous_id).continuousAt (x := (0:ℝ)) (f := fun r => s-r))
        |>.continuousWithinAt (s := Ioi 0) |>.tendsto
  have h₂ : Tendsto (fun r : ℝ => s+r) (𝓝[>] 0) (𝓝 s) := by
    simpa only [add_zero] using
      ((continuous_const.add continuous_id).continuousAt (x := (0:ℝ)) (f := fun r => s+r))
        |>.continuousWithinAt (s := Ioi 0) |>.tendsto
  obtain ⟨r,hr,ha,hb,hup⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 (min s (D-s)) from
    Ioo_mem_nhdsGT (lt_min hs.1 (sub_pos.mpr hs.2))).and ((h₁.eventually hline).and
      ((h₂.eventually hline').and (hpair.eventually (flat_upper hF))))).exists
  have hdist := plane_distanceTo_triangle hk hQ hm t t (γ (s-r)) (δ (s+r))
  have hp := lt_min_iff.mp hr.2
  rw [hγ.time ⟨sub_nonneg.mpr hp.1.le,by linarith [hs.2,hr.1]⟩,
    hδ.time ⟨add_nonneg hs.1.le hr.1.le,by linarith [hp.2]⟩] at hdist
  have hdiff : P (δ (s+r)) - P (γ (s-r)) = (r:ℂ) * (w+v) := by
    rw [he] at ha
    rw [show P (δ (s+r)) - P (γ (s-r)) =
      P (δ (s+r)) - P (δ s) - (P (γ (s-r)) - P (δ s)) by ring,hb,ha]
    push_cast
    ring
  change distanceTo k Q t (γ (s-r)) {δ (s+r)} ≤ ‖P (δ (s+r)) - P (γ (s-r))‖ at hup
  rw [hdiff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1] at hup
  have heq : v = w := unit_eq_of_long_sum hv hw
    ((mul_le_mul_iff_right₀ hr.1).mp (by linarith))
  have hpair' : Tendsto (fun r => (γ r,δ r)) (𝓝 s) (𝓝 (γ s,γ s)) := by
    simpa only [he] using ((hγ.2.1.prodMk hδ.2.1).continuousAt (x := s)).tendsto
  filter_upwards [hline,hline',hpair'.eventually (flat_upper hF)] with r ha hb hu
  rw [he,heq] at ha
  have he' := sub_left_inj.mp (ha.trans hb.symm)
  change distanceTo k Q t (γ r) {δ r} ≤ ‖P (δ r) - P (γ r)‖ at hu
  rw [he',sub_self,norm_zero] at hu
  by_contra h
  exact (plane_distanceTo_pos hk hQ hm t (Ne.symm h)).not_ge hu


theorem IsGeodesicSegment.eq_end_of_meeting (hγ : IsGeodesicSegment k Q t D γ)
    (hδ : IsGeodesicSegment k Q t D δ) (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : s ∈ Ioo 0 D)
    (he : γ s = δ s) : γ D = δ D := by
  classical
  let f := fun r : ℝ => if γ r = δ r then (1:ℝ) else 0
  have h (r : ℝ) (hr : r ∈ Ioo 0 D) : HasDerivAt f 0 r := by
    by_cases he' : γ r = δ r
    · apply (hasDerivAt_const r (1:ℝ)).congr_of_eventuallyEq
      filter_upwards [hγ.agree_near hδ hk hQ hm hr he'] with x hx
      exact ite_eq_left hx
    · apply (hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [(hγ.2.1.sub hδ.2.1).continuousAt.eventually_ne
        (sub_ne_zero.mpr he')] with x hx
      exact ite_eq_right (sub_ne_zero.mp hx)
  apply tendsto_nhds_unique_of_eventuallyEq
    ((hγ.2.1.tendsto D).mono_left (nhdsWithin_le_nhds (s := Iio D)))
    ((hδ.2.1.tendsto D).mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsLT (hs.1.trans hs.2)] with r hr
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (show DifferentiableOn ℝ f (Ioo 0 D) from fun x hx =>
      (h x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h x hx).deriv) hr hs
  by_contra hn
  simp [f,he,hn] at hconst

open scoped ComplexConjugate

theorem inner_segment_nonreal (hk : 0 < k) (hm : m < k)
    (hγ : IsGeodesicSegment k (X^m) 1 D γ) (he : (γ D).im ≠ 0)
    (hs : s ∈ Ioo 0 D) : (γ s).im ≠ 0 := by
  have hδ : IsGeodesicSegment k (X^m) 1 D (fun s => conj (γ s)) := by
    refine ⟨by simp only [hγ.1,map_one],continuous_star.comp hγ.2.1,?_⟩
    intro r u hr hr' hu
    rw [← hγ.2.2 r u hr hr' hu]
    apply congrArg sInf
    have h := inner_cost_reflection k m (conj (γ r)) (conj (γ u))
    rw [starRingEnd_self_apply,starRingEnd_self_apply] at h
    exact h.antisymm (inner_cost_reflection k m _ _)
  intro h
  exact he (Complex.conj_eq_iff_im.mp
    (hδ.eq_end_of_meeting hγ hk (pow_ne_zero _ X_ne_zero)
      (inner_multiplicity hm) hs (Complex.conj_eq_iff_im.mpr h)))

end HeunSpectralTrees.Geometry
