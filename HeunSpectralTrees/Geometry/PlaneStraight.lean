module

public import HeunSpectralTrees.Geometry.PlaneRegular
public import HeunSpectralTrees.Geometry.Straight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Straightening in a regular coordinate for a noncylindrical metric -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial MeasureTheory Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ}
variable {t z x y : ℂ} {F : ℂ → ℂ} {γ : ℝ → ℂ} {s : ℝ}

theorem plane_flat_chord_le_distance (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    {δ : ℝ} (hreg : ∀ w, distanceTo k Q t z {w} < δ → IsFlatAt (density k Q t) F w)
    (hsmall : distanceTo k Q t z {x} + ‖F y - F x‖ ≤ δ) :
    ‖F y - F x‖ ≤ distanceTo k Q t x {y} := by
  apply le_csInf (plane_pathCosts_nonempty hk hQ hm t x y)
  rintro u ⟨T,v,hT,hv,hfin,hf,he⟩
  have hfinish : position x v T = y := mem_singleton_iff.mp hfin
  change IntervalIntegrable (speed k Q t x v) volume 0 T at hf
  rw [← hfinish,he]
  by_contra! h
  apply h.not_ge
  apply flat_chord_le_cost hT hv hf
  intro s hs
  apply hreg
  apply (plane_distanceTo_triangle hk hQ hm t z x _).trans_lt
  rw [← hfinish] at hsmall
  exact (add_lt_add_right ((distanceTo_prefix hv hf hs).trans_lt h) _).trans_le hsmall

/-- A uniform lower estimate for all pairs near the centre, in a
single flat coordinate. -/
theorem plane_flat_lower (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hF : ∀ᶠ x in 𝓝 z, IsFlatAt (density k Q t) F x) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z,z), ‖F p.2 - F p.1‖ ≤ distanceTo k Q t p.1 {p.2} := by
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp hF
  obtain ⟨δ,hδ,hexit⟩ := positive_exit_cost k hQ t z hr
  have hreg (w) (hw : distanceTo k Q t z {w} < δ) : IsFlatAt (density k Q t) F w := by
    apply hball w
    rw [mem_ball,dist_eq_norm]
    exact lt_of_not_ge fun h => hw.not_ge
      (le_csInf (plane_pathCosts_nonempty hk hQ hm t z w) (hexit w h))
  have hc := hF.self_of_nhds.continuousAt
  have hD : Continuous (fun p : ℂ × ℂ => distanceTo k Q t z {p.1}) :=
    (plane_continuous_distanceTo hk hQ hm t).comp (continuous_const.prodMk continuous_fst)
  have hcont : ContinuousAt (fun p : ℂ × ℂ =>
      distanceTo k Q t z {p.1} + ‖F p.2 - F p.1‖) (z,z) :=
    hD.continuousAt.add ((hc.comp continuous_snd.continuousAt).sub
      (hc.comp continuous_fst.continuousAt)).norm
  have hh : distanceTo k Q t z {z} + ‖F z - F z‖ < δ := by
    simpa [distanceTo_self] using hδ
  filter_upwards [hcont.eventually (gt_mem_nhds hh)] with p hp
  exact plane_flat_chord_le_distance hk hQ hm hreg hp.le

theorem plane_flat_distance (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hF : ∀ᶠ x in 𝓝 z, IsFlatAt (density k Q t) F x) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z,z), distanceTo k Q t p.1 {p.2} = ‖F p.2 - F p.1‖ :=
  ((flat_upper hF).and (plane_flat_lower hk hQ hm hF)).mono fun _ h => le_antisymm h.1 h.2

theorem IsGeodesicRay.local_line (hγ : IsGeodesicRay k Q t γ)
    (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s)
    {P : ℂ → ℂ} (hP : ∀ᶠ x in 𝓝 (γ s), IsFlatAt (density k Q t) P x) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ᶠ r in 𝓝 s, P (γ r) - P (γ s) = ((r-s:ℝ):ℂ) * v := by
  apply line_of_local_isometry (F := fun r => P (γ r))
  have hc : ContinuousAt (fun p : ℝ × ℝ => (γ p.1,γ p.2)) (s,s) :=
    ((hγ.2.1.comp continuous_fst).prodMk (hγ.2.1.comp continuous_snd)).continuousAt
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,s), 0 < p.1 ∧ 0 < p.2 :=
    (show ∀ᶠ u in 𝓝 s, 0 < u from lt_mem_nhds hs).prod_nhds (show ∀ᶠ u in 𝓝 s, 0 < u from lt_mem_nhds hs)
  filter_upwards [hc.eventually (plane_flat_distance hk hQ hm hP),hpos] with p hp hp'
  apply hp.symm.trans
  rcases le_total p.1 p.2 with h|h
  · exact (hγ.2.2 _ _ hp'.1.le h).trans (abs_of_nonneg (sub_nonneg.mpr h)).symm
  · exact (distanceTo_symm k Q t (γ p.1) (γ p.2)).trans
      ((hγ.2.2 _ _ hp'.2.le h).trans ((abs_of_nonneg (sub_nonneg.mpr h)).symm.trans
        (abs_sub_comm _ _)))

end HeunSpectralTrees.Geometry
