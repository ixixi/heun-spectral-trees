module

public import HeunSpectralTrees.Geometry.PlaneSegment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Avoidance and straightness on open minimizing segments -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {Q : Polynomial ℂ} {D s : ℝ} {t : ℂ} {γ δ : ℝ → ℂ}

theorem IsGeodesicSegment.regular (hγ : IsGeodesicSegment k Q t D γ)
    (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) {s : ℝ} (hs : s ∈ Ioo 0 D) :
    γ s ≠ t ∧ Q.eval (γ s) ≠ 0 := by
  have ht : γ s ≠ t := by
    intro he
    have hdist := hγ.2.2 0 s le_rfl hs.1.le hs.2.le
    rw [hγ.1,he,distanceTo_self,sub_zero] at hdist
    exact hs.1.ne hdist
  refine ⟨ht,fun h => ?_⟩
  obtain ⟨ε,hε,hshort⟩ := plane_root_shortcut hk hQ hm ht h
  let f := fun u => ‖γ u - γ s‖
  have hc : Continuous f := (hγ.2.1.sub continuous_const).norm
  have h₀ : 0 < f 0 := norm_pos_iff.mpr (sub_ne_zero.mpr fun he =>
    ht (he.symm.trans (hγ.1)))
  have hs₁ : s < D := hs.2
  have h₁ : 0 < f D := by
    apply norm_pos_iff.mpr
    intro he
    have hdist := hγ.2.2 s D hs.1.le hs.2.le le_rfl
    rw [sub_eq_zero.mp he,distanceTo_self] at hdist
    linarith
  obtain ⟨R,hR,hR'⟩ := exists_between (lt_min hε (lt_min h₀ h₁))
  obtain ⟨hRε,hR''⟩ := lt_min_iff.mp hR'
  obtain ⟨hR₀,hR₁⟩ := lt_min_iff.mp hR''
  have hz : f s = 0 := by simp [f]
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc' hs.1.le hc.continuousOn
    ⟨hz.trans_le hR.le,hR₀.le⟩
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc hs₁.le hc.continuousOn
    ⟨hz.trans_le hR.le,hR₁.le⟩
  have hbad := hshort R hR hRε (γ r) (γ u) hr' hu'
  rw [hγ.2.2 _ _ hr.1 (hr.2.trans hu.1) hu.2,hγ.2.2 _ _ hr.1 hr.2 hs.2.le,
    hγ.2.2 _ _ hs.1.le hu.1 hu.2] at hbad
  linarith


theorem IsGeodesicSegment.time (hγ : IsGeodesicSegment k Q t D γ) (hs : s ∈ Icc 0 D) :
    distanceTo k Q t t {γ s} = s := by
  have h := hγ.2.2 0 s le_rfl hs.1 hs.2
  rwa [hγ.1,sub_zero] at h

theorem IsGeodesicSegment.local_line (hγ : IsGeodesicSegment k Q t D γ)
    (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : s ∈ Ioo 0 D)
    {P : ℂ → ℂ} (hP : ∀ᶠ x in 𝓝 (γ s), IsFlatAt (density k Q t) P x) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ᶠ r in 𝓝 s, P (γ r) - P (γ s) = ((r-s:ℝ):ℂ) * v := by
  apply line_of_local_isometry (F := fun r => P (γ r))
  have hc : ContinuousAt (fun p : ℝ × ℝ => (γ p.1,γ p.2)) (s,s) :=
    ((hγ.2.1.comp continuous_fst).prodMk (hγ.2.1.comp continuous_snd)).continuousAt
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,s), p.1 ∈ Ioo 0 D ∧ p.2 ∈ Ioo 0 D :=
    (show ∀ᶠ u in 𝓝 s, u ∈ Ioo 0 D from isOpen_Ioo.mem_nhds hs).prod_nhds
      (show ∀ᶠ u in 𝓝 s, u ∈ Ioo 0 D from isOpen_Ioo.mem_nhds hs)
  filter_upwards [hc.eventually (plane_flat_distance hk hQ hm hP),hpos] with p hp hp'
  apply hp.symm.trans
  rcases le_total p.1 p.2 with h|h
  · exact (hγ.2.2 _ _ hp'.1.1.le h hp'.2.2.le).trans (abs_of_nonneg (sub_nonneg.mpr h)).symm
  · exact (distanceTo_symm k Q t (γ p.1) (γ p.2)).trans
      ((hγ.2.2 _ _ hp'.2.1.le h hp'.1.2.le).trans ((abs_of_nonneg (sub_nonneg.mpr h)).symm.trans
        (abs_sub_comm _ _)))

end HeunSpectralTrees.Geometry
