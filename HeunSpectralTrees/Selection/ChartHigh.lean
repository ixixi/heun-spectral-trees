module

public import HeunSpectralTrees.Selection.ChartEndHeight
public import HeunSpectralTrees.Geometry.Ray
import Mathlib.Tactic.Linarith

/-!
# The high level sets of the auxiliary potential
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Polynomial Set Bornology
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {μ : ProbabilityMeasure ℂ}

theorem auxiliary_high_iff (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    ∀ᶠ L in atTop, ∀ w, w ∈ highLevel k Q t L ↔ auxiliaryPotential μ w = L := by
  have h := auxiliary_end_height hk hd hQ hs he
  rw [atTop_basis_Ioi.cobounded_of_norm.eventually_iff] at h
  obtain ⟨R,_,hR⟩ := h
  let B := max R (endRadius Q t)
  obtain ⟨C,hC,hc⟩ := endHeight_bound_all hk hd hQ t
  have hcont := continuous_auxiliaryPotential hk hd hm hs he
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) B).exists_bound_of_continuousOn hcont.continuousOn
  filter_upwards [eventually_gt_atTop (Real.log B + C),eventually_gt_atTop M] with L hL hL' w
  by_cases hw : B < ‖w‖
  · obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hw
    have he' : auxiliaryPotential μ w = endHeight k Q t w :=
      hR (show w ∈ norm ⁻¹' Ioi R from h₁)
    rw [he']
    exact ⟨fun h ↦ h.2,fun h ↦ ⟨h₂.le,h⟩⟩
  constructor
  · intro hw'
    have h₁ := (one_le_endRadius Q t).trans hw'.1
    have h₂ := (abs_le.mp ((hc w hw'.1).trans (div_le_self hC.le h₁))).2
    rw [hw'.2] at h₂
    exfalso
    linarith [Real.log_le_log (zero_lt_one.trans_le h₁) (not_lt.mp hw)]
  · intro he'
    have hh := hM w (show w ∈ closedBall 0 B by
      rw [mem_closedBall,dist_zero_right]; exact not_lt.mp hw)
    rw [Real.norm_eq_abs,he'] at hh
    exact False.elim (hL'.not_ge ((le_abs_self L).trans hh))

end HeunSpectralTrees.Selection
