module

public import HeunSpectralTrees.Geometry.Additive
public import HeunSpectralTrees.Geometry.Ray
public import HeunSpectralTrees.Geometry.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Comparison at infinity and continuity of the renormalized height -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t u z : ℂ} {e s L : ℝ} {γ : ℝ → ℂ}

/-- Transfer a distance bound along one ray to a bound for the
renormalized height. The end coordinates need not share their levels. -/
theorem IsShortestRay.bound_of_compare (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 ≤ s)
    (hL : RegularLevel k Q u L) (hz : z = u ∨ z ∈ highLevel k Q u L)
    (h : ∀ w, distanceTo k Q u z {w} ≤ e + distanceTo k Q t (γ s) {w}) :
    metricHeight k Q t + s ≤ e + L - distanceTo k Q u z (highLevel k Q u L) := by
  by_contra! hbad
  let b := (metricHeight k Q t + s - (e + L - distanceTo k Q u z (highLevel k Q u L)))/3
  have hb : 0 < b := by unfold b; linarith
  obtain ⟨C,hC,hc⟩ := endHeight_bound_all hk hd hQ t
  obtain ⟨D,hD,hdd⟩ := endHeight_bound_all hk hd hQ u
  have hesc := hγ.escape hk hd hQ hm
  obtain ⟨r,hr,hJ,h₁,h₂,h₃,h₄⟩ := ((hγ.eventually_height hk hd hQ hm).and
    ((eventually_ge_atTop s).and ((eventually_ge_atTop (L+2*b-metricHeight k Q t)).and
      ((hesc.eventually (eventually_ge_atTop (endRadius Q u))).and
       ((hesc.eventually (eventually_ge_atTop (C/b))).and
        (hesc.eventually (eventually_ge_atTop (D/b)))))))).exists
  have hn := zero_lt_one.trans_le ((one_le_endRadius Q u).trans h₂)
  have h₅ := (abs_le.mp (hc (γ r) hr.1)).2.trans
    ((div_le_iff₀ hn).mpr (by linarith [(div_le_iff₀ hb).mp h₃] : C ≤ b * ‖γ r‖))
  rw [hr.2] at h₅
  have h₆ := (neg_le_abs (endHeight k Q u (γ r) - Real.log ‖γ r‖)).trans
    ((hdd (γ r) h₂).trans ((div_le_iff₀ hn).mpr
      (by linarith [(div_le_iff₀ hb).mp h₄] : D ≤ b * ‖γ r‖)))
  have hhigh : L ≤ endHeight k Q u (γ r) := by linarith
  have hl := (hL.1.lower hhigh hk hd hm hz (show γ r ∈ highLevel k Q u
    (endHeight k Q u (γ r)) from ⟨h₂,rfl⟩)).trans (h (γ r))
  rw [hγ.2.2.1 s r hs hJ] at hl
  linarith [show 3*b = metricHeight k Q t + s -
    (e + L - distanceTo k Q u z (highLevel k Q u L)) by unfold b; ring]

theorem height_le_of_compare (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (h : ∀ w, distanceTo k Q u u {w} ≤ e + distanceTo k Q t t {w}) :
    metricHeight k Q t ≤ e + metricHeight k Q u := by
  obtain ⟨γ,hγ,_⟩ := exists_shortestRay hk hd hQ hm t
  obtain ⟨L,hL⟩ := (eventually_regularLevel hk hd hQ u).exists
  have hh := hγ.bound_of_compare hk hd hQ hm (s := 0) le_rfl hL
    (Or.inl (show u = u from rfl)) (e := e) (by rw [hγ.1 0 le_rfl]; exact h)
  rw [hL.height hk hd hQ hm]
  unfold levelCost
  linarith

theorem continuous_metricHeight (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    Continuous (metricHeight k Q) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [Metric.continuousAt_iff]
  intro ε hε
  let b := ε/3
  have hb : 0 < b := by unfold b; linarith
  obtain ⟨r,hr,hnear⟩ := uniform_disk hk hd hm t t hb
  obtain ⟨δ,hδ,hcomp⟩ := compare_marks_additive hk hd hQ hm t hb
  refine ⟨min 1 (min r δ),by positivity,fun u hu => ?_⟩
  rw [dist_eq_norm] at hu
  obtain ⟨hu₁,hu₂,hu₃⟩ := (show ‖u-t‖ < 1 ∧ ‖u-t‖ < r ∧ ‖u-t‖ < δ by
    simpa only [lt_min_iff] using hu)
  have ht : ‖t-t‖ ≤ δ := by simpa using hδ.le
  have hsmall := hnear u hu₁.le u hu₂.le
  have h₁ : metricHeight k Q t ≤ b+b + metricHeight k Q u := by
    apply height_le_of_compare hk hd hQ hm
    intro w
    refine (distanceTo_triangle hk hd hm u u t w).trans ?_
    rw [distanceTo_symm k Q u u t]
    linarith [hcomp t u ht hu₃.le w]
  have h₂ : metricHeight k Q u ≤ b+b + metricHeight k Q t := by
    apply height_le_of_compare hk hd hQ hm
    intro w
    linarith [hcomp u t hu₃.le ht w, distanceTo_triangle hk hd hm u t u w]
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [show 3*b = ε by unfold b; ring]

end HeunSpectralTrees.Geometry
