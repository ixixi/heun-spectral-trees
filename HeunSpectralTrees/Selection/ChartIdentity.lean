module

public import HeunSpectralTrees.Selection.ChartIntegral
public import HeunSpectralTrees.Selection.ChartUnique
import Mathlib.Tactic.Linarith

/-!
# The unregularized potential and its distance formula on the whole plane
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Polynomial Set Bornology
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {μ : ProbabilityMeasure ℂ}

theorem auxiliary_log_identity (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    logKernel μ = auxiliaryPotential μ ∧
      (∀ z : ℂ, Integrable (fun x ↦ Real.log ‖z-x‖) (μ : Measure ℂ)) ∧
      NullSingletonClass (μ : Measure ℂ) := by
  have h := logKernel_integrable_identity hs (continuous_auxiliaryPotential hk hd hm hs he)
    (auxiliaryPotential_ae hk hd hm hs he)
  refine ⟨funext fun z ↦ (h z).2.2,fun z ↦ (h z).2.1,⟨fun z ↦ ?_⟩⟩
  exact measure_eq_zero_iff_ae_notMem.mpr (h z).1

theorem auxiliary_log_distance (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    ∀ᶠ L in atTop, ∀ z, logKernel μ z =
      if endRadius Q t ≤ ‖z‖ ∧ L < endHeight k Q t z then endHeight k Q t z
      else L - distanceTo k Q t z (highLevel k Q t L) := by
  rw [(auxiliary_log_identity hk hd hm hs he).1]
  have h := auxiliary_end_height hk hd hQ hs he
  rw [atTop_basis_Ioi.cobounded_of_norm.eventually_iff] at h
  obtain ⟨R,_,hR⟩ := h
  let B := max R (endRadius Q t)
  obtain ⟨C,hC,hc⟩ := endHeight_bound_all hk hd hQ t
  have hcont := continuous_auxiliaryPotential hk hd hm hs he
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) B).exists_bound_of_continuousOn hcont.continuousOn
  filter_upwards [eventually_gt_atTop (Real.log B + C),eventually_gt_atTop M,
    auxiliary_high_iff hk hd hQ hm hs he,eventually_regularLevel hk hd hQ t]
    with L hL hL' hl hreg z
  split_ifs with hz
  · obtain ⟨hz,hz'⟩ := hz
    apply hR
    change R < ‖z‖
    by_contra! hle
    have h₁ := (one_le_endRadius Q t).trans hz
    have h₂ := (abs_le.mp ((hc z hz).trans (div_le_self hC.le h₁))).2
    linarith [Real.log_le_log (zero_lt_one.trans_le h₁) (hle.trans (le_max_left R (endRadius Q t)))]
  · have hx : auxiliaryPotential μ z ≤ L := by
      by_cases hw : B < ‖z‖
      · obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hw
        rw [hR (show z ∈ norm ⁻¹' Ioi R from h₁)]
        exact not_lt.mp fun h ↦ hz ⟨h₂.le,h⟩
      have hh := hM z (show z ∈ closedBall 0 B by
        rw [mem_closedBall,dist_zero_right]; exact not_lt.mp hw)
      rw [Real.norm_eq_abs] at hh
      exact (le_abs_self _).trans (hh.trans hL'.le)
    obtain ⟨y,hy,hy'⟩ := auxiliary_ascent hk hd hQ hm hs he z (sub_nonneg.mpr hx)
    obtain ⟨w,hw,hw'⟩ := compact_nearest hk hd hm t z hreg.2.2 hreg.2.1
    have hh : y ∈ highLevel k Q t L := (hl y).mpr (by linarith)
    have hu := (distanceTo_le_point hk hd hm t z hh).trans_eq hy
    have hl' := auxiliaryPotential_diff hk hd hm hs he z w
    rw [(hl w).mp hw,← hw'] at hl'
    linarith

end HeunSpectralTrees.Selection
