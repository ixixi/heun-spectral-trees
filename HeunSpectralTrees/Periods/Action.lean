module

public import HeunSpectralTrees.Periods.RotatePeriod
import Mathlib.Tactic.Ring

/-! # Actions of ordinary arcs of the covering and their derivatives -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {t s : ℂ} {z y : ℝ → ℂ} {R : ℝ}

def actionGerm (k : ℕ) (t : ℂ) (z y : ℝ → ℂ) :=
  transportIntegral (-(k:ℂ)⁻¹) t (invGap t z) (omegaDensity z y)

def etaGerm (k : ℕ) (t : ℂ) (z y : ℝ → ℂ) :=
  transportIntegral (alpha k) t (invGap t z) (pathDensity t z y)

theorem action_integral (k : ℕ) (t s : ℂ) (z y : ℝ → ℂ) :
    actionGerm k t z y s = ∫ x, omegaDensity z (shiftedLift k t s z y) x ∂pathMeasure := by
  unfold actionGerm transportIntegral
  apply integral_congr_ae
  filter_upwards with x
  simp only [transportTerm,transportFactor,omegaDensity,shiftedLift,shiftFactor,rising_zero,
    pow_zero,one_mul,neg_neg,Nat.cast_zero,sub_zero]
  ring

theorem action_derivative_term (k : ℕ) (t s : ℂ) (z y : ℝ → ℂ) (x : ℝ) :
    transportTerm (-(k:ℂ)⁻¹) 1 t (invGap t z) (omegaDensity z y) s x =
      -(k:ℂ)⁻¹ * transportTerm (alpha k) 0 t (invGap t z) (pathDensity t z y) s x := by
  have hr : rising (-(k:ℂ)⁻¹) 1 = -(k:ℂ)⁻¹ := by
    simpa using rising_succ (-(k:ℂ)⁻¹) 0
  simp only [transportTerm,transportFactor,omegaDensity,pathDensity,hr,rising_zero,neg_neg,
    Nat.cast_one,Nat.cast_zero,sub_zero,pow_zero,pow_one,
    show -alpha k = (k:ℂ)⁻¹ - 1 by unfold alpha; ring]
  simp only [invGap,div_eq_mul_inv]
  ring

theorem action_derivative (k : ℕ) (hR : 0 < R)
    (hu : ContinuousOn (invGap t z) (Ioo 0 1))
    (hb : ∀ x ∈ Ioo (0 : ℝ) 1, ‖invGap t z x‖ ≤ R)
    (hi : Integrable (omegaDensity z y) pathMeasure)
    (hs : s ∈ ball t (1/(2*R))) :
    HasDerivAt (actionGerm k t z y) (-(k:ℂ)⁻¹ * etaGerm k t z y s) s := by
  have hd := transportTerm_integral_derivative (-(k:ℂ)⁻¹) 0 hR hu hb hi hs
  simp only [zero_add,action_derivative_term,integral_const_mul] at hd
  exact hd

theorem eta_integral (k : ℕ) (hR : 0 < R)
    (hb : ∀ x ∈ Ioo (0 : ℝ) 1, ‖invGap t z x‖ ≤ R)
    (hn : ∀ x ∈ Ioo (0 : ℝ) 1, z x - t ≠ 0)
    (hs : s ∈ ball t (1/(2*R))) (y : ℝ → ℂ) :
    etaGerm k t z y s = ∫ x, pathDensity s z (shiftedLift k t s z y) x ∂pathMeasure := by
  unfold etaGerm transportIntegral
  apply integral_congr_ae
  filter_upwards [show Ioo (0 : ℝ) 1 ∈ ae pathMeasure from ae_restrict_mem measurableSet_Ioo]
    with x hx
  have h := Complex.slitPlane_ne_zero (transport_slit hR (ball_subset_closedBall hs) (hb x hx))
  simpa only [rising_zero,pow_zero,one_mul] using shifted_term k 0 y (hn x hx) (s := s) h

theorem compact_action (k : ℕ) (hz : ContinuousOn z (Icc 0 1))
    (hy : ContinuousOn y (Icc 0 1)) (hd : ContinuousOn (deriv z) (Icc 0 1))
    (hn : ∀ x ∈ Icc (0 : ℝ) 1, z x - t ≠ 0) :
    AnalyticAt ℂ (actionGerm k t z y) t ∧ AnalyticAt ℂ (etaGerm k t z y) t ∧
    ∀ᶠ s in 𝓝 t, HasDerivAt (actionGerm k t z y)
      (-(k:ℂ)⁻¹ * (∫ x, pathDensity s z (shiftedLift k t s z y) x ∂pathMeasure)) s := by
  have hu : ContinuousOn (invGap t z) (Icc 0 1) :=
    (hz.sub continuousOn_const).inv₀ hn
  obtain ⟨r,hr⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hR : 0 < max 1 r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hb (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : ‖invGap t z x‖ ≤ max 1 r :=
    (hr x (Ioo_subset_Icc_self hx)).trans (le_max_right _ _)
  have hw : Integrable (omegaDensity z y) pathMeasure :=
    ((hy.mul hd).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have he : Integrable (pathDensity t z y) pathMeasure :=
    (((hy.div (hz.sub continuousOn_const) hn).mul hd).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hu' := hu.mono Ioo_subset_Icc_self
  refine ⟨transport_analytic _ _ hR hu' hb hw,transport_analytic _ _ hR hu' hb he,?_⟩
  filter_upwards [ball_mem_nhds t (by positivity : 0 < 1/(2*max 1 r))] with s hs
  rw [← eta_integral k hR hb (fun x hx => hn x (Ioo_subset_Icc_self hx)) hs y]
  exact action_derivative k hR hu' hb hw hs

end HeunSpectralTrees.Periods
