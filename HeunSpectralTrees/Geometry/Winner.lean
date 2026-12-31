module

public import HeunSpectralTrees.Geometry.CompleteRay
public import HeunSpectralTrees.Geometry.RayValue

/-! # Equality characterizes minimizing extensions -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t z : ℂ} {P G : ℂ → ℂ} {r ρ R s : ℝ}

theorem EndPatch.equality_ray (h : EndPatch k Q t P G r ρ) (hr : 0 < r)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hz : z ≠ 0) (hz' : z⁻¹ ∈ ball (0:ℂ) r)
    (hc : distanceTo k Q t t {z} ≤ s)
    (he : -Real.log ‖endMap P z⁻¹‖ - s = metricHeight k Q t) :
    ∃ γ, IsShortestRay k Q t γ ∧ γ s = z ∧
      ∀ u ≥ s, γ u = endExtension G (endMap P z⁻¹) ((u-s:ℝ):ℂ) := by
  let w := endMap P z⁻¹
  have hw : w ∈ ball (0:ℂ) ρ := (h.2.2.1 _ hz').2.2.2
  have hn : w ≠ 0 := mul_ne_zero (inv_ne_zero hz) (Complex.exp_ne_zero _)
  obtain ⟨hes,hh⟩ := asymptotic_height hk hd hQ t (inv_ne_zero hn) (h.extension_limit hr hw hn)
  rw [norm_inv,Real.log_inv,show -Real.log ‖w‖ = metricHeight k Q t+s from sub_eq_iff_eq_add.mp he] at hh
  have h₀ : endExtension G w (↑(0:ℝ)) = z := by
    rw [Complex.ofReal_zero,endExtension,neg_zero,Complex.exp_zero,mul_one,
      (h.2.2.1 _ hz').2.2.1,inv_inv]
  obtain ⟨γ,hγ,hγ₀,hγ'⟩ := shortest_through hk hd hQ hm
    (f := fun u => endExtension G w u) (fun _ _ hu huv => h.extend_cost hk hd hQ hw hn hu huv)
    hes hh (by rwa [h₀])
  exact ⟨γ,hγ,hγ₀.trans h₀,hγ'⟩

theorem EndPatch.exactly_when_minimal (h : EndPatch k Q t P G r ρ) (hr : 0 < r)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hR : 0 < R) (hout : ∀ γ, IsShortestRay k Q t γ →
      ∀ u > R, γ u ≠ 0 ∧ (γ u)⁻¹ ∈ ball (0:ℂ) r) (hs : R < s)
    (hz : z ≠ 0) (hz' : z⁻¹ ∈ ball (0:ℂ) r)
    (hc : distanceTo k Q t t {z} ≤ s) :
    -Real.log ‖endMap P z⁻¹‖ - s = metricHeight k Q t ↔
      ∃ γ, IsShortestRay k Q t γ ∧ γ s = z := by
  constructor
  · intro he
    obtain ⟨γ,hγ,he',_⟩ := h.equality_ray hr hk hd hQ hm hz hz' hc he
    exact ⟨γ,hγ,he'⟩
  · rintro ⟨γ,hγ,rfl⟩
    exact h.ray_value hr hk hd hQ hm hγ hR (hout γ hγ) hs

end HeunSpectralTrees.Geometry
