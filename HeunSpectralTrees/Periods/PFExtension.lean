module

public import HeunSpectralTrees.Periods.PicardDisk
public import HeunSpectralTrees.Periods.PicardUnique
public import HeunSpectralTrees.Periods.PFBound
public import HeunSpectralTrees.Periods.PFOff
import Mathlib.Tactic.Linarith

/-! # Simultaneous continuation from either side through any ordinary point -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ}

/-- The ball depends only on the differential equation and the center.
In particular the open set need not contain its center. -/
theorem pf_continuation (hk : 2 ≤ k) (ht : Q.eval t ≠ 0) :
    ∃ r > 0, ∀ (U : Set ℂ) (F : ℂ → ℂ), IsOpen U → U.Nonempty → Convex ℝ U →
      U ⊆ ball t r → AnalyticOnNhd ℂ F U →
      (∀ z ∈ U, pfOperator k Q F z = -1/((k:ℂ)-1)) →
      ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball t r) ∧ EqOn G F U ∧
        ∀ z ∈ ball t r, pfOperator k Q G z = -1/((k:ℂ)-1) := by
  let K := pfBound k Q t+1
  have hk₀ := (pf_system_bounds k Q t).1
  have hK : 1 ≤ K := by unfold K; linarith
  have hk' : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp
    (((Q.continuous.continuousAt (x := t)).eventually_ne ht).and
      ((pf_bound_continuous hk ht).eventually (gt_mem_nhds (show pfBound k Q t < K by
        unfold K; linarith))))
  let r := min d ((1/2)/K/2)
  have hr : 0 < r := lt_min hd (by positivity)
  have hr' : 2*r*K ≤ 1/2 := by
    rw [← le_div_iff₀ hk',mul_comm,← le_div_iff₀ two_pos]
    exact min_le_right _ _
  have hh (z : ℂ) (hz : z ∈ ball t r) := hd' (ball_subset_ball (min_le_left _ _) hz)
  have hb (z : ℂ) (hz : z ∈ ball t r) : ‖pfSystem k Q z 0‖ ≤ K :=
    (pf_system_bounds k Q z).2.1.trans (le_of_lt (hh z hz).2)
  have hl (z : ℂ) (hz : z ∈ ball t r) (x y : Fin k → ℂ) :
      ‖pfSystem k Q z x - pfSystem k Q z y‖ ≤ K*‖x-y‖ :=
    ((pf_system_bounds k Q z).2.2 x y).trans
      (mul_le_mul_of_nonneg_right (le_of_lt (hh z hz).2) (norm_nonneg _))
  refine ⟨r,hr,?_⟩
  rintro U F hu ⟨a,ha⟩ hv hs hf he
  obtain ⟨g,hg,h₀⟩ := picard_disk (hs ha) hK hr' hb hl
    (pf_system_diff hk fun z hz => (hh z hz).1) (pfJet k F a)
  have h₁ := picard_unique hv hs ha hK hr' hl (fun z hz => h₀ z (hs hz))
    (fun z hz => pfJet_deriv hk (hh z (hs hz)).1 (hf z hz) (he z hz)) hg
  let i : Fin k := ⟨0,by omega⟩
  let G := fun z => g z i
  have hG : AnalyticOnNhd ℂ G (ball t r) := by
    intro z hz
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    exact (isOpen_ball.eventually_mem hz).mono fun w hw =>
      (hasDerivAt_pi.mp (h₀ w hw) i).differentiableAt
  have heq : EqOn G F U := by
    intro z hz
    rw [show G z = g z i from rfl,h₁ hz,pfJet,show i.val = 0 from rfl,iteratedDeriv_zero]
  refine ⟨G,hG,heq,?_⟩
  have h₂ : pfOperator k Q G =ᶠ[𝓝 a] fun _ => -1/((k:ℂ)-1) := by
    filter_upwards [hu.mem_nhds ha] with w hw
    exact (pf_congr k Q (heq.eventuallyEq_of_mem (hu.mem_nhds hw))).trans (he w hw)
  exact fun z hz => (pf_analytic k Q hG).eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) (convex_ball t r).isPreconnected (hs ha) h₂ hz

end HeunSpectralTrees.Periods
