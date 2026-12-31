module

public import HeunSpectralTrees.Geometry.Anchor
import Mathlib.Tactic.Linarith

/-! # Closedness of the family of rays under motion of the tip -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {a z : ℂ} {s L : ℝ} {γ : ℝ → ℂ}
variable {ι : Type*} {l : Filter ι} [l.NeBot] {T : ι → ℂ} {G : ι → ℝ → ℂ}

theorem limit_ray_height (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (ht : Tendsto T l (𝓝 a)) (hz : Tendsto (fun i => G i s) l (𝓝 z))
    (hr : ∀ᶠ i in l, IsShortestRay k Q (T i) (G i))
    (hs : 0 ≤ s) (hL : RegularLevel k Q a L) (h : z ∈ highLevel k Q a L) :
    metricHeight k Q a + s ≤ L := by
  by_contra! hb
  let e := (metricHeight k Q a + s - L)/3
  have he : 0 < e := by unfold e; linarith
  have hH := ((continuous_metricHeight hk hd hQ hm).tendsto a).comp ht
  have hD := distanceTo_tendsto_diagonal hk hd hm ht hz
  obtain ⟨i,hi,hc,h₁,h₂⟩ := (hr.and ((ht.eventually (compare_at_anchor hk hd hQ hm a z he)).and
    ((hD.eventually (gt_mem_nhds he)).and (hH.eventually
      (lt_mem_nhds (by linarith : metricHeight k Q a - e < metricHeight k Q a)))))).exists
  have hcmp (w : ℂ) :
      distanceTo k Q a z {w} ≤ (e+e) + distanceTo k Q (T i) (G i s) {w} := by
    linarith [hc w, distanceTo_triangle hk hd hm (T i) z (G i s) w]
  have hu := hi.bound_of_compare hk hd hQ hm hs hL (Or.inr h) hcmp
  change metricHeight k Q a - e < metricHeight k Q (T i) at h₂
  unfold e at *
  linarith [distanceTo_nonneg k Q a z (highLevel k Q a L)]

theorem geodesic_escape (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hg : ∀ s : ℝ, 0 ≤ s → distanceTo k Q a a {γ s} = s) :
    Tendsto (fun s => ‖γ s‖) atTop atTop := by
  obtain ⟨B,hB,h⟩ := distance_growth hk hd hQ hm a
  apply tendsto_atTop.2
  intro C
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (B*(1+C+‖a‖))] with s hs hs'
  have hu := h (γ s)
  rw [hg s hs] at hu
  apply le_of_mul_le_mul_left _ hB
  nlinarith [mul_le_mul_of_nonneg_left (norm_sub_le (γ s) a) hB.le]

theorem regular_at_infinity (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (a : ℂ) (h : Tendsto (fun s => ‖γ s‖) atTop atTop) :
    ∀ᶠ s in atTop, endRadius Q a ≤ ‖γ s‖ ∧
      RegularLevel k Q a (endHeight k Q a (γ s)) := by
  obtain ⟨C,hC,hc⟩ := endHeight_bound_all hk hd hQ a
  have he := h.eventually (eventually_ge_atTop (endRadius Q a))
  refine he.and (Filter.Tendsto.eventually ?_ (eventually_regularLevel hk hd hQ a))
  apply tendsto_atTop.2
  intro L
  filter_upwards [he,(Real.tendsto_log_atTop.comp h).eventually
    (eventually_ge_atTop (L+C))] with s hs hs'
  change L+C ≤ Real.log ‖γ s‖ at hs'
  linarith [(abs_le.mp ((hc _ hs).trans
    (div_le_self hC.le ((one_le_endRadius Q a).trans hs)))).1]

theorem isShortestRay_of_tendsto (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (ht : Tendsto T l (𝓝 a)) (hg : Tendsto G l (𝓝 γ))
    (hr : ∀ᶠ i in l, IsShortestRay k Q (T i) (G i)) :
    IsShortestRay k Q a γ := by
  have hγ := tendsto_pi_nhds.mp hg
  have h₀ (s : ℝ) (hs : s ≤ 0) : γ s = a :=
    tendsto_nhds_unique_of_eventuallyEq (hγ s) ht (hr.mono fun _ h => h.1 s hs)
  have hseg (s r : ℝ) (hs : 0 ≤ s) (hsr : s ≤ r) :
      distanceTo k Q a (γ s) {γ r} = r-s :=
    tendsto_nhds_unique_of_eventuallyEq
      (distanceTo_tendsto_joint hk hd hQ hm ht (hγ s) (hγ r)) tendsto_const_nhds
      (hr.mono fun _ h => h.2.2.1 s r hs hsr)
  have htime (s : ℝ) (hs : 0 ≤ s) : distanceTo k Q a a {γ s} = s := by
    simpa only [h₀ 0 le_rfl,sub_zero] using hseg 0 s le_rfl hs
  have hesc := geodesic_escape hk hd hQ hm htime
  have he := regular_at_infinity hk hd hQ a hesc
  refine ⟨h₀,continuous_arclength hk hd hm h₀ hseg,hseg,?_⟩
  filter_upwards [(levelCost_tendsto hk hd hQ hm a).eventually he,
    eventually_regularLevel hk hd hQ a] with H hH hreg
  let s := levelCost k Q a H
  let L := endHeight k Q a (γ s)
  have hz : γ s ∈ highLevel k Q a L := ⟨hH.1,rfl⟩
  have hs : 0 ≤ s := levelCost_nonneg _ _ _ _
  have h₁ := limit_ray_height hk hd hQ hm ht (hγ s) hr hs hH.2 hz
  have h₂ : levelCost k Q a L ≤ s :=
    (distanceTo_le_point hk hd hm a a hz).trans_eq (htime s hs)
  have h₃ : metricHeight k Q a = L - levelCost k Q a L := hH.2.height hk hd hQ hm
  have h₄ : metricHeight k Q a = H - s := hreg.height hk hd hQ hm
  exact ⟨hH.1,show L = H by linarith⟩

end HeunSpectralTrees.Geometry
