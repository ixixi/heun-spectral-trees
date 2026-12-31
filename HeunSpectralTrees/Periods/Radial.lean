module

public import HeunSpectralTrees.Periods.Lift
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single disk for deforming the exterior period

Write P for the reciprocal polynomial. The coordinate s = τ P(w)^(1/k)
satisfies tw = 1 - s^k. On the disk |s| < 2 the transformed differential
is holomorphic when |t| is large.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {r : ℝ} {w : ℂ × ℂ → ℂ} {t z τ : ℂ}

def rootFactor (k : ℕ) (Q : ℂ[X]) (z : ℂ) := Q.reverse.eval z ^ (k : ℂ)⁻¹

def rootRegion (k : ℕ) (Q : ℂ[X]) (z : ℂ) : Prop :=
  Q.reverse.eval z ∈ Complex.slitPlane ∧ ‖rootFactor k Q z‖ < 2

theorem rootFactor_pow (hk : 0 < k) (Q : ℂ[X]) (z : ℂ) :
    (rootFactor k Q z) ^ k = Q.reverse.eval z :=
  Complex.cpow_nat_inv_pow _ hk.ne'

theorem rootFactor_analytic (k : ℕ) (hz : Q.reverse.eval z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (rootFactor k Q) z :=
  (show AnalyticAt ℂ (fun u => Q.reverse.eval u) z from
    analyticAt_id.aeval_polynomial Q.reverse).cpow analyticAt_const hz

theorem rootRegion.nonzero (h : rootRegion k Q z) (hk : 0 < k) : rootFactor k Q z ≠ 0 := by
  intro he
  have hv := rootFactor_pow hk Q z
  rw [he, zero_pow hk.ne'] at hv
  exact Complex.slitPlane_ne_zero h.1 hv.symm

theorem rootRegion_near_zero (k : ℕ) (hQ : Q.Monic) :
    ∀ᶠ z in 𝓝 0, rootRegion k Q z := by
  have hz : Q.reverse.eval 0 ∈ Complex.slitPlane := by
    rw [eval_zero_reverse hQ]
    exact Complex.one_mem_slitPlane
  have he : ‖rootFactor k Q 0‖ < 2 := by simp [rootFactor, eval_zero_reverse hQ]
  exact ((Q.reverse.hasDerivAt 0).continuousAt.eventually
    (Complex.isOpen_slitPlane.mem_nhds hz)).and
    ((rootFactor_analytic k hz).continuousAt.norm.eventually (gt_mem_nhds he))

theorem eventually_rootRegion (k : ℕ) (hQ : Q.Monic) (B : ℝ) :
    ∀ᶠ t in cobounded ℂ, ∀ z : ℂ, ‖z‖ ≤ B → rootRegion k Q (z/t) := by
  obtain ⟨R, hR, hr⟩ := Metric.eventually_nhds_iff.mp (rootRegion_near_zero k hQ)
  filter_upwards [eventually_cobounded_le_norm ((B+1)/R), eventually_ne_cobounded 0] with t ht hn
  intro z hz
  apply hr
  rw [dist_zero_right, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hn)]
  linarith [(div_le_iff₀ hR).mp ht]

theorem eventually_band_region (k : ℕ) (hQ : Q.Monic) (r : ℝ) :
    ∀ᶠ t in cobounded ℂ, ∀ w : ℂ × ℂ → ℂ, onBand k Q r w t →
      ∀ τ : ℂ, ‖τ ^ k‖ ≤ 1 → rootRegion k Q (w (t,τ)) := by
  have hc : Continuous (fun z => Q.reverse.eval z) :=
    continuous_iff_continuousAt.mpr fun z => (Q.reverse.hasDerivAt z).continuousAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hc.continuousOn
  filter_upwards [eventually_rootRegion k hQ (1+B), eventually_ne_cobounded 0] with t ht hn
  intro w hw τ hτ
  have h := hw τ (hτ.trans_lt (by norm_num))
  have he := h.2.2.1
  have hb := hB (w (t,τ)) (by rw [mem_closedBall, dist_zero_right]; exact h.2.1.le)
  have hv : ‖t * w (t,τ)‖ ≤ 1+B := by
    rw [he]
    apply (norm_sub_le _ _).trans
    rw [norm_one, norm_mul]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) hτ).trans hb)
  simpa only [mul_div_cancel_left₀ _ hn] using ht _ hv

def radialDensity (k : ℕ) (Q : ℂ[X]) (t s : ℂ) :=
  (t * rootFactor k Q ((1 - s ^ k)/t))⁻¹

theorem radialDensity_exact (hk : 0 < k) (hQ : Q.Monic) :
    ∀ᶠ t in cobounded ℂ, DifferentiableOn ℂ (radialDensity k Q t) (ball 0 2) ∧
      ∃ F : ℂ → ℂ, ∀ s : ℂ, ‖s‖ < 2 →
      HasDerivAt F (radialDensity k Q t s) s := by
  filter_upwards [eventually_rootRegion k hQ (1 + 2^k), eventually_ne_cobounded 0] with t ht hn
  have ha : DifferentiableOn ℂ (radialDensity k Q t) (ball 0 2) := by
    intro s hs
    rw [mem_ball, dist_zero_right] at hs
    have hb := ht (1 - s ^ k) (by
      apply (norm_sub_le _ _).trans
      rw [norm_one, norm_pow]
      exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hs.le _))
    have hd : DifferentiableAt ℂ (fun u => (1 - u ^ k)/t) s := by fun_prop
    have hE := (rootFactor_analytic k hb.1).differentiableAt.comp s hd
    have hG := hE.const_mul t
    exact (hG.inv (mul_ne_zero hn (hb.nonzero hk))).differentiableWithinAt
  obtain ⟨F,hF⟩ := ha.isExactOn_ball
  exact ⟨ha, F, fun s hs => hF s (by rwa [mem_ball, dist_zero_right])⟩

end HeunSpectralTrees.Periods
