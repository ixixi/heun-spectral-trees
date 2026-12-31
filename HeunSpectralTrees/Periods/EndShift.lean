module

public import HeunSpectralTrees.Periods.OnRay
public import HeunSpectralTrees.Periods.PiecePF
import Mathlib.Tactic.FieldSimp

/-! # Matching the shifted germ all along a reciprocal tail -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t s w : ℂ} {x R : ℝ}

theorem end_gap (hr : endRegion k Q t w) (hw : w ≠ 0)
    (hs : s ∈ closedBall t 1) (hx : x ∈ Ioc (0:ℝ) 1) :
    endZ w x - s ≠ 0 := by
  have hxn := Complex.ofReal_ne_zero.mpr hx.1.ne'
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.1.ne') hw
  rw [endZ,show ((x:ℂ)*w)⁻¹-s = (1-s*(x*w))/(x*w) by field_simp]
  exact div_ne_zero (Complex.slitPlane_ne_zero ((hr x (Ioc_subset_Icc_self hx)).2 s hs)) hn

theorem end_gap_bound (hr : endRegion k Q t w) (hw : w ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ Ioc (0:ℝ) 1, ‖invGap t (endZ w) x‖ ≤ R := by
  have hc : ContinuousOn (fun x : ℝ => (x:ℂ)*w/(1-t*(x*w))) (Icc 0 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun x hx => Complex.slitPlane_ne_zero ((hr x hx).2 t (mem_closedBall_self zero_le_one))
  obtain ⟨r,h⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max 1 r,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x hx
  have hxn := Complex.ofReal_ne_zero.mpr hx.1.ne'
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.1.ne') hw
  rw [invGap,endZ,show ((x:ℂ)*w)⁻¹-t = (1-t*(x*w))/(x*w) by field_simp,inv_div]
  exact (h x (Ioc_subset_Icc_self hx)).trans (le_max_right _ _)

theorem end_shift (hk : 2 ≤ k) (hd : Q.natDegree = k+1)
    (hr : endRegion k Q t w) (hw : w ≠ 0)
    (hR : 0 < R) (hb : ∀ x ∈ Ioc (0:ℝ) 1, ‖invGap t (endZ w) x‖ ≤ R)
    (hs : s ∈ ball t (min 1 (1/(2*R)))) (hx : x ∈ Ioc (0:ℝ) 1) :
    endY k Q w s x = shiftedLift k t s (endZ w) (endY k Q w t) x := by
  let U := ball t (min 1 (1/(2*R)))
  have ht : t ∈ U := mem_ball_self (by positivity)
  have hc := hr x (Ioc_subset_Icc_self hx)
  have hk' : 0 < k := by omega
  have ha : AnalyticOnNhd ℂ (fun a => endY k Q w a x) U := by
    intro a hu
    have he := hc.2 a (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hu))
    exact analyticAt_const.mul (((analyticAt_const.sub
      (analyticAt_id.mul analyticAt_const)).cpow analyticAt_const he).div
        analyticAt_const (hc.1.nonzero hk'))
  have hA : AnalyticOnNhd ℂ
      (fun a => shiftedLift k t a (endZ w) (endY k Q w t) x) U := by
    intro a hu
    have he := transport_slit hR (ball_subset_closedBall
      (ball_subset_ball (min_le_right _ _) hu)) (hb x hx)
    exact analyticAt_const.mul ((analyticAt_const.sub
      ((analyticAt_id.sub analyticAt_const).mul analyticAt_const)).cpow analyticAt_const he)
  have hn := end_gap hr hw (mem_closedBall_self zero_le_one) hx
  have hp := fun u => end_cover hk' hd hw hx.1 hc.1 u
  exact ha.eqOn_of_preconnected_of_eventuallyEq hA (convex_ball t _).isPreconnected ht
    (match_lift hk hn (hp t) (ha t ht).continuousAt rfl (Eventually.of_forall hp)) hs

theorem end_eta_integrable (hk : 0 < k) (hr : endRegion k Q t w) (hw : w ≠ 0) :
    Integrable (pathDensity t (endZ w) (endY k Q w t)) pathMeasure := by
  have hc : ContinuousOn (endChange k Q w t) (Icc 0 1) :=
    (endChange_continuous hk hr).comp (f := fun x => (t,x)) (by fun_prop)
      fun _ h => ⟨mem_closedBall_self zero_le_one,h⟩
  have he : Integrable (endChange k Q w t) pathMeasure :=
    (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  apply (he.const_mul (k:ℂ)).congr
  filter_upwards [show Ioo (0:ℝ) 1 ∈ ae pathMeasure from ae_restrict_mem measurableSet_Ioo]
    with x hx
  rw [← end_eta _ _ hw _ hx.1,mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hk.ne')]

end HeunSpectralTrees.Periods
