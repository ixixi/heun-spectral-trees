module

public import HeunSpectralTrees.Periods.OmegaArc
public import HeunSpectralTrees.Periods.TipBridgePeriod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The action across the initial bridge -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t w y v b a d : ℂ} {F J G H C D : ℂ → ℂ} {R r : ℝ}

theorem TipCut.small_root (ha : TipCut k t w y C R F G) (hk : 0 < k)
    (hr : 0 < R) : ‖G t‖ < min 1 (R/2) := by
  have hp : 0 < min 1 (R/2) := lt_min zero_lt_one (half_pos hr)
  rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) hp.le hk.ne',← norm_pow,ha.start.1]
  linarith [ha.small,pow_pos hp k]

theorem initial_marked_arc (hk : 2 ≤ k)
    (hf : TipPatch k Q t R F) (ha : TipCut k t w y C R F G) (hb : TipCut k t v b D R F H) :
    MarkedArc k Q t w y v b (D-C) (tipAction k v H F t - tipAction k w G F t) := by
  have hk' : 0 < k := by omega
  let u := bridge (G t) (H t)
  let z := initialZ k t (G t) (H t)
  let Y := initialY k t (G t) (H t) F
  have h := ordinary_initial hk' hf ha hb
  refine ⟨z,Y,h,?_,?_,?_,?_,initial_period hk hf ha hb,?_⟩
  · simp [z,initialZ,bridge_start (ha.init_ne hk'),ha.start.1]
  · simp [Y,initialY,initialZ,bridge_start (ha.init_ne hk'),ha.start.1,ha.start.2]
  · simp [z,initialZ,bridge_end (hb.init_ne hk'),hb.start.1]
  · simp [Y,initialY,initialZ,bridge_end (hb.init_ne hk'),hb.start.1,hb.start.2]
  obtain ⟨P,h₀,hP⟩ := start_primitive hk' (min_le_left (1:ℝ) (R/2))
    ((min_le_right _ _).trans (half_le_self hf.pos.le)) (fun z hz => (hf.factor _ hz).1)
  have ha' := ha.small_root hk' hf.pos
  have hb' := hb.small_root hk' hf.pos
  have hd (x : ℝ) (hx : x ∈ uIcc 0 1) :
      HasDerivAt (fun x => P (u x)) (omegaDensity z Y x) x := by
    rw [uIcc_of_le zero_le_one] at hx
    have hs : u x ∈ ball 0 (min 1 (R/2)) := by
      rw [mem_ball,dist_zero_right]
      exact (bridge_norm_le (ha.init_ne hk') (hb.init_ne hk') hx).trans_lt (max_lt ha' hb')
    have hu : HasDerivAt u (deriv u x) x :=
      ((bridge_smooth _ _).differentiable one_ne_zero x).hasDerivAt
    have hz := (hu.fun_pow k).const_add t
    apply ((hP _ hs).comp x hu).congr_deriv
    rw [startForm,omegaDensity,show deriv z x = _ from hz.deriv]
    change _ = u x * F (t + u x^k) * _
    rw [← pow_sub_one_mul hk'.ne' (u x)]
    ring
  rw [h.action_base,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (h.action_smooth.intervalIntegrable_of_Icc zero_le_one), start_integral hk' ha.start.1 ha' h₀ hP,
    start_integral hk' hb.start.1 hb' h₀ hP]
  simp [u,bridge_start (ha.init_ne hk'),bridge_end (hb.init_ne hk')]

theorem same_tip_action (hk : 0 < k) (hle : r ≤ R)
    (hf : TipPatch k Q t R F) (ha : TipCut k t w y C R F G)
    (hj : TipPatch k Q t r J) (hb : TipCut k t w y C r J H) :
    tipAction k w H J t = tipAction k w G F t := by
  obtain ⟨u,_,hu⟩ := hf.compare hj hk hle
  have he : G t = u * H t := by
    apply mul_right_cancel₀ (hf.ne hk (ball_subset_closedBall ha.inside))
    rw [ha.start.2,mul_comm u,mul_assoc,← hu w hb.inside,hb.start.2]
  apply integral_congr_ae
  filter_upwards [show Ioo (0:ℝ) 1 ∈ ae pathMeasure from ae_restrict_mem measurableSet_Ioo]
    with x hx
  have hz := (convex_ball t r).segment_subset (mem_ball_self hj.pos) hb.inside
    (tip_segment k w t (Ioo_subset_Icc_self hx))
  rw [omegaDensity,omegaDensity,tipY,tipY,he,hu _ hz]
  ring

theorem join_initial_marked (hk : 2 ≤ k)
    (hf : TipPatch k Q t R F) (ha : TipCut k t w y C R F G)
    (hj : TipPatch k Q t r J) (hb : TipCut k t v b D r J H) :
    MarkedArc k Q t w y v b (D-C) (tipAction k v H J t - tipAction k w G F t) := by
  rcases le_total r R with h|h
  · obtain ⟨_,hb'⟩ := hb.extend hf hj (by omega) h
    rw [same_tip_action (by omega) h hf hb' hj hb]
    exact initial_marked_arc hk hf ha hb'
  obtain ⟨_,ha'⟩ := ha.extend hj hf (by omega) h
  rw [same_tip_action (by omega) h hj ha' hf ha]
  exact initial_marked_arc hk hj ha' hb

end HeunSpectralTrees.Periods
