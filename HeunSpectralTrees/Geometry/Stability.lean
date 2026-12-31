module

public import HeunSpectralTrees.Geometry.Ascent
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

/-! # Independence of the level and simultaneous hitting times -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {L H : ℝ}

/-- Distance from the moving tip to an exterior level. -/
def levelCost (k : ℕ) (Q : Polynomial ℂ) (t : ℂ) (L : ℝ) : ℝ :=
  distanceTo k Q t t (highLevel k Q t L)

theorem levelCost_nonneg (k : ℕ) (Q : Polynomial ℂ) (t : ℂ) (L : ℝ) :
    0 ≤ levelCost k Q t L := distanceTo_nonneg _ _ _ _ _

def RegularLevel (k : ℕ) (Q : Polynomial ℂ) (t : ℂ) (L : ℝ) : Prop :=
  IsHigh k Q t L ∧ (highLevel k Q t L).Nonempty ∧ IsCompact (highLevel k Q t L)

theorem eventually_regularLevel (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (t : ℂ) : ∀ᶠ L in atTop, RegularLevel k Q t L :=
  (eventually_isHigh hk hd hQ t).and (compact_high_levels hk hd hQ t)

theorem RegularLevel.cost (hL : RegularLevel k Q t L) (hH : RegularLevel k Q t H)
    (hLH : L ≤ H) (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    levelCost k Q t H = levelCost k Q t L + (H-L) := by
  obtain ⟨x,hx,hx'⟩ := compact_nearest hk hd hm t t hL.2.2 hL.2.1
  obtain ⟨y,hy,hy'⟩ := hL.1.lift hLH hk hd hQ hm hx hH.2.2
  obtain ⟨z,hz,hz'⟩ := compact_nearest hk hd hm t t hH.2.2 hH.2.1
  unfold levelCost
  apply le_antisymm
  · rw [hx', ← hy']
    exact (distanceTo_le_point hk hd hm t t hy).trans (distanceTo_triangle hk hd hm t t x y)
  · rw [hz']
    exact hL.1.lower hLH hk hd hm (Or.inl rfl) hz

/-- The renormalized length is eventually constant. -/
theorem RegularLevel.height (hL : RegularLevel k Q t L)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    metricHeight k Q t = L - levelCost k Q t L := by
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop L, eventually_regularLevel hk hd hQ t] with H hLH hH
  change L - levelCost k Q t L = H - levelCost k Q t H
  rw [hL.cost hH hLH hk hd hQ hm]
  linarith

theorem levelCost_tendsto (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t : ℂ) :
    Tendsto (levelCost k Q t) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [eventually_ge_atTop (B + metricHeight k Q t),
    eventually_regularLevel hk hd hQ t] with H hB hH
  linarith [hH.height hk hd hQ hm]

/-- A minimizing segment to H crosses every regular level below H at
the prescribed time. No simultaneous choice of minimizers is assumed. -/
theorem RegularLevel.segment (hH : RegularLevel k Q t H)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    ∃ p : ℝ → ℂ, (∀ s, distanceTo k Q t t {p s} ≤ max 0 s) ∧
      (∀ s ≤ 0, p s = t) ∧
      (∀ r s : ℝ, 0 ≤ r → r ≤ s → s ≤ levelCost k Q t H →
        distanceTo k Q t (p r) {p s} = s-r) ∧
      ∀ L ≤ H, RegularLevel k Q t L → p (levelCost k Q t L) ∈ highLevel k Q t L := by
  obtain ⟨z,hz,he⟩ := compact_nearest hk hd hm t t hH.2.2 hH.2.1
  let D := levelCost k Q t H
  have hD : 0 ≤ D := levelCost_nonneg k Q t H
  have he' : D = distanceTo k Q t t {z} := he
  obtain ⟨γ,hc,h₀,h₁,hγ⟩ := geodesic_between hk hd hQ hm t t z he' hD
  let p := γ ∘ projIcc 0 D hD
  have hp : Continuous p := hc.comp continuous_projIcc
  have hstart (s : ℝ) (hs : s ≤ 0) : p s = t := by
    rw [show p s = γ (projIcc 0 D hD s) from rfl,projIcc_of_le_left _ hs]
    exact h₀
  have hend : p D = z := by
    rw [show p D = γ (projIcc 0 D hD D) from rfl,projIcc_of_mem _ (right_mem_Icc.mpr hD)]
    exact h₁
  have hseg (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ D) :
      distanceTo k Q t (p r) {p s} = s-r := by
    change distanceTo k Q t (γ (projIcc 0 D hD r)) {γ (projIcc 0 D hD s)} = s-r
    rw [hγ,projIcc_of_mem hD (show r ∈ Icc 0 D from ⟨hr,hrs.trans hs⟩),
      projIcc_of_mem hD (show s ∈ Icc 0 D from ⟨hr.trans hrs,hs⟩)]
    exact abs_of_nonneg (sub_nonneg.mpr hrs)
  refine ⟨p,fun s => ?_,hstart,hseg,fun L hLH hL => ?_⟩
  · have hh := hγ ⟨0,le_rfl,hD⟩ (projIcc 0 D hD s)
    rw [h₀,sub_zero,abs_of_nonneg (projIcc 0 D hD s).property.1] at hh
    exact hh.trans_le (max_le_max le_rfl (min_le_right D s))
  · obtain ⟨s,hs,hmid,_⟩ := hL.1.crossing hLH hD hp.continuousOn
      (Or.inl (hstart 0 le_rfl)) (hend.symm ▸ hz)
    have ha := hseg 0 s le_rfl hs.1 hs.2
    rw [hstart 0 le_rfl,sub_zero] at ha
    have hb := hseg s D hs.1 hs.2 le_rfl
    rw [hend] at hb
    have hlo : levelCost k Q t L ≤ s := (distanceTo_le_point hk hd hm t t hmid).trans_eq ha
    have hhi := hL.1.lower hLH hk hd hm (Or.inr hmid) hz
    rw [hb] at hhi
    have hcost : D = levelCost k Q t L + (H-L) := hL.cost hH hLH hk hd hQ hm
    have hs' : s = levelCost k Q t L := by
      linarith [distanceTo_nonneg k Q t (p s) (highLevel k Q t L)]
    exact hs' ▸ hmid

end HeunSpectralTrees.Geometry
