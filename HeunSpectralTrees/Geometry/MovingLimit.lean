module

public import HeunSpectralTrees.Geometry.MovingHeight
public import HeunSpectralTrees.Geometry.Limit
import Mathlib.Tactic.Linarith

/-! # Limits of rays under simultaneous splitting of roots -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set
open scoped Topology

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {a z : ℂ} {γ : ℝ → ℂ} {s L : ℝ}
variable {ι : Type*} {l : Filter ι} [l.NeBot] {T : ι → ℂ} {X : ι → Fin (k+1) → ℂ}
variable {G : ι → ℝ → ℂ}

theorem moving_ray_height (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (hX : Tendsto X l (𝓝 ξ)) (ht : Tendsto T l (𝓝 a)) (hz : Tendsto (fun i => G i s) l (𝓝 z))
    (hr : ∀ᶠ i in l, IsShortestRay k (rootPolynomial (X i)) (T i) (G i))
    (hs : 0 ≤ s) (hL : RegularLevel k (rootPolynomial ξ) a L)
    (h : z ∈ highLevel k (rootPolynomial ξ) a L) :
    metricHeight k (rootPolynomial ξ) a + s ≤ L := by
  by_contra! hb
  let Q := rootPolynomial ξ
  let e := (metricHeight k Q a + s - L)/3
  have he : 0 < e := by unfold e Q; linarith
  have hH := moving_height_tendsto hk hm hX ht
  have hD := moving_diagonal hm hX ht hz
  obtain ⟨i,hi,hm',hc,h₁,h₂⟩ := (hr.and ((hX.eventually
    (eventually_multiplicity_lt hm)).and (((hX.prodMk_nhds ht).eventually
      (moving_additive hk hm a z he)).and ((hD.eventually (gt_mem_nhds he)).and
        (hH.eventually (lt_mem_nhds
          (by linarith : metricHeight k Q a - e < metricHeight k Q a))))))).exists
  have hd' := natDegree_rootPolynomial (X i)
  have hcmp (w : ℂ) : distanceTo k Q a z {w} ≤
      (e+e) + distanceTo k (rootPolynomial (X i)) (T i) (G i s) {w} := by
    have hh : |distanceTo k (rootPolynomial (X i)) (T i) z {w} - distanceTo k Q a z {w}| ≤ e :=
      hc w
    linarith [(abs_le.mp hh).1,distanceTo_triangle hk hd' hm' (T i) z (G i s) w]
  have hu := hi.compare_surface hk hd' (monic_rootPolynomial _) hm'
    (natDegree_rootPolynomial ξ) (monic_rootPolynomial ξ) hm hs hL (Or.inr h) hcmp
  unfold e Q at *
  linarith [distanceTo_nonneg k (rootPolynomial ξ) a z (highLevel k (rootPolynomial ξ) a L)]

theorem isShortestRay_of_moving (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (hX : Tendsto X l (𝓝 ξ)) (ht : Tendsto T l (𝓝 a)) (hg : Tendsto G l (𝓝 γ))
    (hr : ∀ᶠ i in l, IsShortestRay k (rootPolynomial (X i)) (T i) (G i)) :
    IsShortestRay k (rootPolynomial ξ) a γ := by
  have hd := natDegree_rootPolynomial ξ
  have hQ := monic_rootPolynomial ξ
  have hγ := tendsto_pi_nhds.mp hg
  have h₀ (s : ℝ) (hs : s ≤ 0) : γ s = a :=
    tendsto_nhds_unique_of_eventuallyEq (hγ s) ht (hr.mono fun _ h => h.1 s hs)
  have hseg (s r : ℝ) (hs : 0 ≤ s) (hsr : s ≤ r) :
      distanceTo k (rootPolynomial ξ) a (γ s) {γ r} = r-s :=
    tendsto_nhds_unique_of_eventuallyEq
      (moving_distance_tendsto hk hm hX ht (hγ s) (hγ r)) tendsto_const_nhds
      (hr.mono fun _ h => h.2.2.1 s r hs hsr)
  have htime (s : ℝ) (hs : 0 ≤ s) : distanceTo k (rootPolynomial ξ) a a {γ s} = s := by
    simpa only [h₀ 0 le_rfl,sub_zero] using hseg 0 s le_rfl hs
  have hesc := geodesic_escape hk hd hQ hm htime
  have he := regular_at_infinity hk hd hQ a hesc
  refine ⟨h₀,continuous_arclength hk hd hm h₀ hseg,hseg,?_⟩
  filter_upwards [(levelCost_tendsto hk hd hQ hm a).eventually he,
    eventually_regularLevel hk hd hQ a] with H hH hreg
  let s := levelCost k (rootPolynomial ξ) a H
  let L := endHeight k (rootPolynomial ξ) a (γ s)
  have hz : γ s ∈ highLevel k (rootPolynomial ξ) a L := ⟨hH.1,rfl⟩
  have hs : 0 ≤ s := levelCost_nonneg _ _ _ _
  have h₁ := moving_ray_height hk hm hX ht (hγ s) hr hs hH.2 hz
  have h₂ : levelCost k (rootPolynomial ξ) a L ≤ s :=
    (distanceTo_le_point hk hd hm a a hz).trans_eq (htime s hs)
  have h₃ : metricHeight k (rootPolynomial ξ) a = L - levelCost k (rootPolynomial ξ) a L := hH.2.height hk hd hQ hm
  have h₄ : metricHeight k (rootPolynomial ξ) a = H - s := hreg.height hk hd hQ hm
  exact ⟨hH.1,show L = H by linarith⟩

end HeunSpectralTrees.Geometry
