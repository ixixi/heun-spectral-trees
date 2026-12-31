module

public import HeunSpectralTrees.Geometry.Straight
public import HeunSpectralTrees.Geometry.NoTip
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # No second intersection of distinct shortest rays -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ δ : ℝ → ℂ} {s u : ℝ}

theorem IsShortestRay.time (hγ : IsShortestRay k Q t γ) (hs : 0 ≤ s) :
    distanceTo k Q t t {γ s} = s := by
  have h := hγ.2.2.1 0 s le_rfl hs
  rwa [hγ.1 0 le_rfl,sub_zero] at h

theorem IsShortestRay.same_time (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (he : γ s = δ u) : s = u :=
  (hγ.time hs).symm.trans ((congrArg (fun x => distanceTo k Q t t {x}) he).trans (hδ.time hu))

theorem unit_eq_of_long_sum {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h : 2 ≤ ‖w+v‖) : v = w := by
  have he : ‖w+v‖^2 + ‖w-v‖^2 = 2*(‖w‖^2+‖v‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im]
    ring
  rw [hv,hw] at he
  exact (sub_eq_zero.mp (norm_eq_zero.mp (show ‖w-v‖ = 0 by nlinarith))).symm

/-- If two shortest rays meet, compare an earlier point on one with
a later point on the other. Their distances from the start give the
lower bound in the triangle inequality, forcing equal tangents. -/
theorem IsShortestRay.agree_near (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s) (he : γ s = δ s) :
    γ =ᶠ[𝓝 s] δ := by
  obtain ⟨ht,hq⟩ := hγ.regular hk hd hm hs
  obtain ⟨P,_,hP⟩ := regular_coordinate hk ht hq
  have hF := hP.mono (fun _ h => h.1)
  have hF' := hF
  rw [he] at hF'
  obtain ⟨v,hv,hline⟩ := hγ.local_line hk hd hm hs hF
  obtain ⟨w,hw,hline'⟩ := hδ.local_line hk hd hm hs hF'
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
  obtain ⟨r,hr,ha,hb,hup⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 s from
    Ioo_mem_nhdsGT hs).and ((h₁.eventually hline).and
      ((h₂.eventually hline').and (hpair.eventually (flat_upper hF))))).exists
  have hdist := distanceTo_triangle hk hd hm t t (γ (s-r)) (δ (s+r))
  rw [hγ.time (sub_nonneg.mpr hr.2.le),hδ.time (add_nonneg hs.le hr.1.le)] at hdist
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
  exact (distanceTo_pos hk hd hm t (Ne.symm h)).not_ge hu

/-- Local agreement extends over the connected open time interval. -/
theorem IsShortestRay.eq_of_meeting (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s) (hu : 0 < u)
    (he : γ s = δ u) : γ = δ := by
  classical
  have hsu := hγ.same_time hδ hs.le hu.le he
  subst u
  let f : ℝ → ℝ := fun r => if γ r = δ r then 1 else 0
  have h (r : ℝ) (hr : 0 < r) : HasDerivAt f 0 r := by
    by_cases he' : γ r = δ r
    · apply (hasDerivAt_const r (1:ℝ)).congr_of_eventuallyEq
      filter_upwards [hγ.agree_near hδ hk hd hm hr he'] with x hx
      exact ite_eq_left hx
    · apply (hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [(hγ.2.1.sub hδ.2.1).continuousAt.eventually_ne
        (sub_ne_zero.mpr he')] with x hx
      exact ite_eq_right (sub_ne_zero.mp hx)
  funext r
  rcases le_or_gt r 0 with hr|hr
  · rw [hγ.1 r hr,hδ.1 r hr]
  have hconst := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (show DifferentiableOn ℝ f (Ioi 0) from fun x hx =>
      (h x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h x hx).deriv) hr hs
  by_contra hn
  simp [f,he,hn] at hconst

end HeunSpectralTrees.Geometry
