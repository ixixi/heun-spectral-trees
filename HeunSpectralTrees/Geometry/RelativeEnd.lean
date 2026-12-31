module

public import HeunSpectralTrees.Geometry.Ray
import Mathlib.Tactic.Linarith

/-! # End coordinates on two different surfaces -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set
open scoped Topology

variable {k : ℕ} {Q P : Polynomial ℂ} {t u z : ℂ} {e s L : ℝ} {γ : ℝ → ℂ}

theorem endHeight_difference_log (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (t : ℂ) (h : Tendsto (fun r => ‖γ r‖) atTop atTop) :
    Tendsto (fun r => endHeight k Q t (γ r) - Real.log ‖γ r‖) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := endHeight_bound_all hk hd hQ t
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (h.const_div_atTop C)
  filter_upwards [h.eventually (eventually_ge_atTop (endRadius Q t))] with r hr
  rw [Real.norm_eq_abs]
  exact hc _ hr

theorem IsShortestRay.relative_end (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hd' : P.natDegree = k+1) (hP : P.Monic) (u : ℂ) :
    Tendsto (fun r => endHeight k P u (γ r) - r) atTop (𝓝 (metricHeight k Q t)) := by
  have h := hγ.escape hk hd hQ hm
  have hh := ((endHeight_difference_log hk hd' hP u h).sub
    (endHeight_difference_log hk hd hQ t h)).add
      (tendsto_const_nhds (x := metricHeight k Q t))
  rw [sub_zero,zero_add] at hh
  apply hh.congr'
  filter_upwards [hγ.eventually_height hk hd hQ hm] with r hr
  linarith [hr.2]

theorem IsShortestRay.compare_surface (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hd' : P.natDegree = k+1) (hP : P.Monic) (hm' : ∀ z : ℂ, P.rootMultiplicity z < k)
    (hs : 0 ≤ s) (hL : RegularLevel k P u L) (hz : z = u ∨ z ∈ highLevel k P u L)
    (h : ∀ w, distanceTo k P u z {w} ≤ e + distanceTo k Q t (γ s) {w}) :
    metricHeight k Q t + s ≤ e + L - distanceTo k P u z (highLevel k P u L) := by
  have hh := hγ.relative_end hk hd hQ hm hd' hP u
  apply le_of_tendsto (hh.add (tendsto_const_nhds (x := s)))
  filter_upwards [hγ.escape hk hd hQ hm |>.eventually (eventually_ge_atTop (endRadius P u)),
    eventually_ge_atTop s,eventually_ge_atTop (L+1-metricHeight k Q t),
    hh.eventually (lt_mem_nhds (show metricHeight k Q t - 1 < metricHeight k Q t by linarith))]
    with r hr hsr hr' he
  have hhigh : L ≤ endHeight k P u (γ r) := by linarith
  have hl := (hL.1.lower hhigh hk hd' hm' hz (show γ r ∈ highLevel k P u
    (endHeight k P u (γ r)) from ⟨hr,rfl⟩)).trans (h (γ r))
  rw [hγ.2.2.1 s r hs hsr] at hl
  linarith

theorem height_compare_surface (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hd' : P.natDegree = k+1) (hP : P.Monic) (hm' : ∀ z : ℂ, P.rootMultiplicity z < k)
    (h : ∀ w, distanceTo k P u u {w} ≤ e + distanceTo k Q t t {w}) :
    metricHeight k Q t ≤ e + metricHeight k P u := by
  obtain ⟨γ,hγ,_⟩ := exists_shortestRay hk hd hQ hm t
  obtain ⟨L,hL⟩ := (eventually_regularLevel hk hd' hP u).exists
  have hh := hγ.compare_surface hk hd hQ hm hd' hP hm' (s := 0) le_rfl hL
    (Or.inl (show u = u from rfl)) (e := e) (by rw [hγ.1 0 le_rfl]; exact h)
  rw [hL.height hk hd' hP hm']
  unfold levelCost
  linarith

end HeunSpectralTrees.Geometry
