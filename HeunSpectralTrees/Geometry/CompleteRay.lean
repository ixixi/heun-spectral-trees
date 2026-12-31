module

public import HeunSpectralTrees.Geometry.ExactEscape
import Mathlib.Tactic.Linarith

/-! # Completing a minimizing segment through a prescribed point -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Set Polynomial Filter Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t z : ℂ} {f : ℝ → ℂ} {c : ℝ}

theorem shortest_through (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hf : ∀ a b, 0 ≤ a → a ≤ b → distanceTo k Q t (f a) {f b} ≤ b-a)
    (hes : Tendsto (fun a => ‖f a‖) atTop atTop)
    (hh : Tendsto (fun a => endHeight k Q t (f a)-a) atTop (𝓝 (metricHeight k Q t + c)))
    (h₀ : distanceTo k Q t t {f 0} ≤ c) :
    ∃ γ, IsShortestRay k Q t γ ∧ γ c = f 0 ∧ ∀ u ≥ c, γ u = f (u-c) := by
  obtain ⟨ht,hhi⟩ := exact_escape hk hd hQ hm hf hes hh h₀
  have hc : 0 ≤ c := (distanceTo_nonneg _ _ _ _ _).trans h₀
  have he : c = distanceTo k Q t t {f 0} := by rw [ht 0 le_rfl,add_zero]
  obtain ⟨g,_,hg₀,hgc,hg⟩ := geodesic_between hk hd hQ hm t t (f 0) he hc
  let γ := fun u : ℝ => if hu : u ∈ Icc 0 c then g ⟨u,hu⟩ else if u < 0 then t else f (u-c)
  have hbase (u : ℝ) (hu : u ≤ 0) : γ u = t := by
    rcases hu.eq_or_lt with h|h
    · subst u
      rw [show γ 0 = g ⟨0,le_rfl,hc⟩ by unfold γ; rw [dite_eq_left (left_mem_Icc.mpr hc)],hg₀]
    · unfold γ
      rw [dite_eq_right (fun hh => h.not_ge hh.1),ite_eq_left h]
  have hlate (u : ℝ) (hu : c ≤ u) : γ u = f (u-c) := by
    unfold γ
    rcases hu.eq_or_lt with h|h
    · subst u
      rw [dite_eq_left (right_mem_Icc.mpr hc),sub_self,hgc]
    · rw [dite_eq_right (fun hh => h.not_ge hh.2),ite_eq_right (hc.trans hu).not_gt]
  have hearly (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ c) :
      distanceTo k Q t (γ u) {γ v} = v-u := by
    unfold γ
    rw [dite_eq_left (show u ∈ Icc 0 c from ⟨hu,huv.trans hv⟩),
      dite_eq_left (show v ∈ Icc 0 c from ⟨hu.trans huv,hv⟩),hg]
    exact abs_of_nonneg (sub_nonneg.mpr huv)
  have htime (u : ℝ) (hu : 0 ≤ u) : distanceTo k Q t t {γ u} = u := by
    rcases le_total u c with h|h
    · simpa only [hbase 0 le_rfl,sub_zero] using hearly 0 u le_rfl hu h
    · rw [hlate u h,ht _ (sub_nonneg.mpr h)]
      ring
  have hend : γ c = f 0 := by rw [hlate c le_rfl,sub_self]
  have hd' (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
      distanceTo k Q t (γ u) {γ v} = v-u := by
    refine le_antisymm ?_ ?_
    · rcases le_total v c with h|h
      · exact (hearly _ _ hu huv h).le
      rcases le_total c u with h'|h'
      · rw [hlate u h',hlate v h]
        exact (hf _ _ (sub_nonneg.mpr h') (by linarith : u-c ≤ v-c)).trans_eq (by ring)
      · have h₁ := hearly u c hu h' le_rfl
        have h₂ := hf 0 (v-c) le_rfl (sub_nonneg.mpr h)
        rw [← hend,← hlate v h,sub_zero] at h₂
        exact (distanceTo_triangle hk hd hm t (γ u) (γ c) (γ v)).trans (by linarith)
    · linarith [distanceTo_triangle hk hd hm t t (γ u) (γ v),htime u hu,htime v (hu.trans huv)]
  refine ⟨γ,⟨hbase,continuous_arclength hk hd hm hbase hd',hd',?_⟩,hend,hlate⟩
  filter_upwards [hhi,(levelCost_tendsto hk hd hQ hm t).eventually (eventually_ge_atTop c)]
    with L hL hlev
  change γ (levelCost k Q t L) ∈ _
  rwa [hlate _ hlev]

end HeunSpectralTrees.Geometry
