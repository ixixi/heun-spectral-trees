module

public import HeunSpectralTrees.Periods.Bridge
public import HeunSpectralTrees.Periods.LiftChart
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A common trivialization for two initial lifts -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t w y : ℂ} {F H G C : ℂ → ℂ} {R r : ℝ}

structure TipPatch (k : ℕ) (Q : ℂ[X]) (t : ℂ) (R : ℝ) (F : ℂ → ℂ) : Prop where
  pos : 0 < R
  factor : ∀ z ∈ closedBall t R, AnalyticAt ℂ F z ∧ Q.eval z * F z ^ k = 1

theorem TipPatch.ne (h : TipPatch k Q t R F) (hk : 0 < k) {x : ℂ}
    (hx : x ∈ closedBall t R) : F x ≠ 0 := by
  intro e
  have he := (h.factor _ hx).2
  simp [e,zero_pow hk.ne'] at he

theorem TipPatch.compare (h : TipPatch k Q t R F) (h' : TipPatch k Q t r H)
    (hk : 0 < k) (hr : r ≤ R) :
    ∃ u : ℂ, u^k = 1 ∧ ∀ z ∈ ball t r, H z = u*F z := by
  have ht := mem_closedBall_self (x := t) h'.pos.le
  have hs : closedBall t r ⊆ closedBall t R := closedBall_subset_closedBall hr
  let u := H t/F t
  have hpow (z) (hz : z ∈ closedBall t r) : H z ^ k = F z ^ k := by
    have he := (h'.factor z hz).2
    exact mul_left_cancel₀ (left_ne_zero_of_mul (he.trans_ne one_ne_zero))
      (he.trans (h.factor _ (hs hz)).2.symm)
  have hu : u ^ k = 1 := by
    unfold u
    rw [div_pow,hpow t ht,div_self (pow_ne_zero _ (h.ne hk (hs ht)))]
  have ha : AnalyticOnNhd ℂ H (ball t r) :=
    fun z hz => (h'.factor _ (ball_subset_closedBall hz)).1
  have hb : AnalyticOnNhd ℂ (fun z => u * F z) (ball t r) :=
    fun z hz => analyticAt_const.mul (h.factor _ (hs (ball_subset_closedBall hz))).1
  have hf := mem_ball_self (x := t) h'.pos
  refine ⟨u,hu,?_⟩
  apply ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_ball t r).isPreconnected hf
  apply agree_power hk (h'.ne hk ht) (ha _ hf).continuousAt.tendsto
  · have he := (hb _ hf).continuousAt.tendsto
    simpa only [u,div_mul_cancel₀ _ (h.ne hk (hs ht))] using he
  filter_upwards [closedBall_mem_nhds t h'.pos] with z hz
  rw [mul_pow,hu,one_mul,hpow z hz]

structure TipCut (k : ℕ) (t w y : ℂ) (C : ℂ → ℂ) (R : ℝ) (F G : ℂ → ℂ) : Prop where
  ordinary : w ≠ t
  inside : w ∈ ball t R
  small : ‖w-t‖ < (min 1 (R/2))^k/2
  power : ∀ᶠ s in 𝓝 t, G s ^ k = w-s
  sheet : ∀ᶠ s in 𝓝 t, G s * F w = y * (1-(s-t)*(w-t)⁻¹)^((k:ℂ)⁻¹)
  period : C =ᶠ[𝓝 t] tipC k w G F

theorem TipCut.extend (h : TipCut k t w y C r H G)
    (hR : TipPatch k Q t R F) (hr : TipPatch k Q t r H)
    (hk : 0 < k) (hle : r ≤ R) :
    ∃ G' : ℂ → ℂ, TipCut k t w y C R F G' := by
  obtain ⟨u,hu,he⟩ := hR.compare hr hk hle
  have hle' : min 1 (r/2) ≤ min 1 (R/2) := min_le_min le_rfl (by gcongr)
  have hn := h.ordinary
  refine ⟨fun s => u*G s,hn,ball_subset_ball hle h.inside,
    h.small.trans_le (by have := hr.pos; gcongr),?_,?_,?_⟩
  · filter_upwards [h.power] with s hs
    rw [mul_pow,hu,one_mul,hs]
  · filter_upwards [h.sheet] with s hs
    rw [← hs,he _ h.inside]
    ring
  apply h.period.trans
  filter_upwards [ball_mem_nhds t hr.pos,continuousAt_id.eventually_ne hn.symm] with s hs hs'
  have hv := sub_ne_zero.mpr (show s ≠ w from hs').symm
  rw [tipC_eq hk hv,tipC_eq hk hv]
  apply integral_congr_ae
  filter_upwards [show Ioo (0:ℝ) 1 ∈ ae pathMeasure from ae_restrict_mem measurableSet_Ioo]
    with x hx
  have hz := (convex_ball t r).segment_subset hs h.inside
    (tip_segment k w s (Ioo_subset_Icc_self hx))
  rw [tipEta,tipEta,he _ hz]
  ring

end HeunSpectralTrees.Periods
