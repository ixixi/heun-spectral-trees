module

public import HeunSpectralTrees.Geometry.AsymptoticHeight
public import HeunSpectralTrees.Geometry.MovingLimit
import Mathlib.Tactic.Linarith

/-! # Comparison with infinity and exactness in case of equality -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t z : ℂ} {f : ℝ → ℂ} {c u L : ℝ}

theorem bound_from_escape (hk : 0 < k) (hd : Q.natDegree = k+1) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hf : ∀ a b, 0 ≤ a → a ≤ b → distanceTo k Q t (f a) {f b} ≤ b-a)
    (hes : Tendsto (fun a => ‖f a‖) atTop atTop)
    (hh : Tendsto (fun a => endHeight k Q t (f a)-a) atTop (𝓝 c))
    (hu : 0 ≤ u) (hL : RegularLevel k Q t L) (hz : z = t ∨ z ∈ highLevel k Q t L) :
    c+u ≤ L - distanceTo k Q t z (highLevel k Q t L) + distanceTo k Q t z {f u} := by
  apply le_of_tendsto (hh.add_const u)
  filter_upwards [hes.eventually (eventually_ge_atTop (endRadius Q t)),eventually_ge_atTop u,
    hh.eventually (lt_mem_nhds (show c-1 < c by linarith)),eventually_ge_atTop (L-c+1)]
    with v hv hvu hv' hv''
  have hhigh : L ≤ endHeight k Q t (f v) := by linarith
  have hlow := hL.1.lower hhigh hk hd hm hz
    (show f v ∈ highLevel k Q t (endHeight k Q t (f v)) from ⟨hv,rfl⟩)
  linarith [hf u v hu hvu,distanceTo_triangle hk hd hm t z (f u) (f v)]

theorem exact_escape (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hf : ∀ a b, 0 ≤ a → a ≤ b → distanceTo k Q t (f a) {f b} ≤ b-a)
    (hes : Tendsto (fun a => ‖f a‖) atTop atTop)
    (hh : Tendsto (fun a => endHeight k Q t (f a)-a) atTop (𝓝 (metricHeight k Q t + c)))
    (h₀ : distanceTo k Q t t {f 0} ≤ c) :
    (∀ u ≥ 0, distanceTo k Q t t {f u} = c+u) ∧
    ∀ᶠ L in atTop, f (levelCost k Q t L-c) ∈ highLevel k Q t L := by
  have htime (u : ℝ) (hu : 0 ≤ u) : distanceTo k Q t t {f u} = c+u := by
    obtain ⟨L,hL⟩ := (eventually_regularLevel hk hd hQ t).exists
    have hv := bound_from_escape hk hd hm hf hes hh hu hL (Or.inl (show t=t from rfl))
    have hc := hL.height hk hd hQ hm
    unfold levelCost at hc
    linarith [distanceTo_triangle hk hd hm t t (f 0) (f u),hf 0 u le_rfl hu]
  refine ⟨htime,?_⟩
  have ht : Tendsto (fun L => levelCost k Q t L-c) atTop atTop :=
    tendsto_atTop.2 fun B => ((levelCost_tendsto hk hd hQ hm t).eventually
      (eventually_ge_atTop (B+c))).mono fun _ h => le_sub_iff_add_le.mpr h
  filter_upwards [ht.eventually (regular_at_infinity hk hd hQ t hes),
    ht.eventually (eventually_ge_atTop 0),eventually_regularLevel hk hd hQ t] with H hH hs hreg
  let u := levelCost k Q t H-c
  let L := endHeight k Q t (f u)
  have hz : f u ∈ highLevel k Q t L := ⟨hH.1,rfl⟩
  have h₁ := bound_from_escape hk hd hm hf hes hh hs hH.2 (Or.inr hz)
  rw [distanceTo_self] at h₁
  have h₂ : levelCost k Q t L ≤ c+u :=
    (distanceTo_le_point hk hd hm t t hz).trans_eq (htime u hs)
  have h₃ : metricHeight k Q t = L - levelCost k Q t L := hH.2.height hk hd hQ hm
  have h₄ : metricHeight k Q t = H - (u+c) := by
    rw [hreg.height hk hd hQ hm]
    unfold u
    ring
  change metricHeight k Q t + c + u ≤ L - _ + 0 at h₁
  exact ⟨hH.1,show L = H by linarith [distanceTo_nonneg k Q t (f u) (highLevel k Q t L)]⟩

end HeunSpectralTrees.Geometry
