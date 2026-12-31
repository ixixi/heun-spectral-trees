module

public import HeunSpectralTrees.Periods.EndBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A regular arc replacing the two tails as a period germ -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t a b s : ℂ} {r : ℝ}

def terminalRadius (k : ℕ) (Q : ℂ[X]) (t : ℂ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ v ∈ ball (0:ℂ) r, endRegion k Q t v

theorem terminalRadius_exists (k : ℕ) (hQ : Q.Monic) (t : ℂ) :
    ∃ r, terminalRadius k Q t r := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (eventually_endRegion k hQ t)
  exact ⟨r,hr,fun _ hv => h hv⟩

theorem terminalRadius.primitive (h : terminalRadius k Q t r)
    (hk : 0 < k) (hs : s ∈ closedBall t 1) :
    ∃ P : ℂ → ℂ, P 0 = 0 ∧ ∀ v ∈ ball (0:ℂ) r, HasDerivAt P (tailForm k Q s v) v := by
  have hd : DifferentiableOn ℂ (tailForm k Q s) (ball (0:ℂ) r) := by
    intro v hv
    have he := h.2 v hv 1 (right_mem_Icc.mpr zero_le_one)
    simp only [ofReal_one,one_mul] at he
    have ha : AnalyticAt ℂ (tailForm k Q s) v :=
      (endFactor_analytic hk he.1 (he.2 s hs)).div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
        (slitPlane_ne_zero (he.2 s hs))
    exact ha.differentiableAt.differentiableWithinAt
  exact hd.isExactOn_ball.with_val_at 0 0

theorem tail_period (hk : 2 ≤ k) (hd : Q.natDegree = k+1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : terminalRadius k Q t r)
    (ha' : ‖a‖ < r) (hb' : ‖b‖ < r) :
    OrdinaryArc k Q t (tailZ a b) (tailY k Q t a b) ∧
    ∀ᶠ s in 𝓝 t, (k:ℂ)⁻¹ * etaGerm k t (tailZ a b) (tailY k Q t a b) s =
      endC k Q a s - endC k Q b s := by
  have hk' : 0 < k := by omega
  have hx (x) (h : x ∈ Icc (0:ℝ) 1) : bridge a b x ∈ ball (0:ℂ) r := by
    rw [mem_ball,dist_zero_right]
    exact (bridge_norm_le ha hb h).trans_lt (max_lt ha' hb')
  have h₁ := fun x h => hr.2 _ (hx x h)
  have harr := ordinary_tail hk' hd h₁
  refine ⟨harr,?_⟩
  filter_upwards [closedBall_mem_nhds t zero_lt_one,tail_selection hk hd h₁,harr.shift hk]
    with s hs h₂ h₃
  obtain ⟨P,h₀,hP⟩ := hr.primitive hk' hs
  let f := pathDensity s (tailZ a b) (shiftedLift k t s (tailZ a b) (tailY k Q t a b))
  have hi : IntervalIntegrable f volume 0 1 := by
    apply h₃.2.1.intervalIntegrable_of_Icc zero_le_one
  have hd' (x : ℝ) (h : x ∈ uIcc 0 1) :
      HasDerivAt (fun x => -P (bridge a b x)) (f x) x := by
    rw [uIcc_of_le zero_le_one] at h
    have hu := (bridge_smooth a b).differentiable one_ne_zero x |>.hasDerivAt
    have hn := bridge_ne a b x
    have h₄ := h₁ x h 1 (right_mem_Icc.mpr zero_le_one)
    simp only [ofReal_one,one_mul] at h₄
    have he := slitPlane_ne_zero (h₄.2 s hs)
    apply ((hP _ (hx x h)).comp x hu).neg.congr_deriv
    unfold f
    rw [pathDensity,h₂ x h,tailForm,tailY,
      show deriv (tailZ a b) x = _ from (hu.inv hn).deriv,tailZ,
      show (bridge a b x)⁻¹-s = (1-s*bridge a b x)/bridge a b x by field_simp]
    field_simp
  have hfinal := intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hi
  rw [bridge_start ha,bridge_end hb] at hfinal
  rw [h₃.2.2,hfinal,tail_value ha ha' h₀ hP,tail_value hb hb' h₀ hP]
  ring

end HeunSpectralTrees.Periods
