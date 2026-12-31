module

public import HeunSpectralTrees.Geometry.InnerRay
import Mathlib.Tactic.Linarith

/-! # Every blow-up limit minimizes on every subarc -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ} {s : ℝ}

theorem innerRay_limit [l.NeBot] (hk : 0 < k) (hm : m < k)
    (hQ : Q ≠ 0) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    (hγ : Tendsto (fun i => innerRay k m P ξ (u i) (G i)) l (𝓝 γ)) :
    IsGeodesicRay k (X^m) 1 γ := by
  have hd (r t : ℝ) : innerDistance k m (γ r) (γ t) = |max 0 t - max 0 r| := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (inner_distance_limit hk hm hQ hM h hp hb
        (tendsto_pi_nhds.mp hγ r) (tendsto_pi_nhds.mp hγ t)) tendsto_const_nhds
    filter_upwards [hg,hb.eventually self_mem_nhdsWithin] with i hi hn
    exact innerRay_distance m hp hn hi r t
  refine ⟨?_,?_,?_⟩
  · intro r hr
    apply tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp hγ r) tendsto_const_nhds
    filter_upwards [hg,hb.eventually self_mem_nhdsWithin] with i hi hn
    exact innerRay_start m hp hn hi hr
  · apply continuous_iff_continuousAt.mpr
    intro r
    apply (plane_distanceTo_tendsto_iff hk (pow_ne_zero _ X_ne_zero)
      (inner_multiplicity hm) 1 (γ r)).mp
    have hc : Continuous (fun t : ℝ => |max 0 t - max 0 r|) := by fun_prop
    have he := hc.tendsto r
    rw [sub_self,abs_zero] at he
    exact he.congr' (Eventually.of_forall fun t => (hd r t).symm)
  · intro r t hr ht
    simpa only [innerDistance,max_eq_right hr,max_eq_right (hr.trans ht),
      abs_of_nonneg (sub_nonneg.mpr ht)] using hd r t

theorem innerRay_eval (hk : 0 < k) (hm : m < k)
    (hQ : Q ≠ 0) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    (hγ : Tendsto (fun i => innerRay k m P ξ (u i) (G i)) l (𝓝 γ)) (hs : Tendsto S l (𝓝 s)) :
    Tendsto (fun i => innerRay k m P ξ (u i) (G i) (S i)) l (𝓝 (γ s)) := by
  apply inner_close_limit hk hm hQ hM h hp hb (tendsto_pi_nhds.mp hγ s)
  have ht := (((tendsto_const_nhds (x := (0:ℝ))).max hs).sub_const (max 0 s)).abs
  rw [sub_self,abs_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hg,hb.eventually self_mem_nhdsWithin] with i hi hn
  exact (innerRay_distance m hp hn hi s (S i)).symm

end HeunSpectralTrees.Geometry
