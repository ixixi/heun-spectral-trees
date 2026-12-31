module

public import HeunSpectralTrees.Geometry.AnnularEscape
public import HeunSpectralTrees.Geometry.CollisionCollar
import Mathlib.Tactic.Linarith

/-! # Uniform and transverse exits from the collision disk -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ}

theorem collision_crossing (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hm' : m < k) (hp : P.eval ξ ≠ 0) :
    ∃ r > (0:ℝ), ∀ᶠ t in 𝓝 ξ, ∀ γ, IsShortestRay k Q t γ →
      ∀ ρ ∈ Ioc (3 * ‖t-ξ‖) r, ∃ c > (0:ℝ), ‖γ c-ξ‖ = ρ ∧
        0 < deriv (fun s => ‖γ s-ξ‖^2) c ∧
        (∀ s < c, ‖γ s-ξ‖ < ρ) ∧ ∀ s > c, ρ < ‖γ s-ξ‖ := by
  obtain ⟨R,hR,he⟩ := annular_escape hk hd hQ hm h hm' hp
  obtain ⟨r,hr,L,hL,hc⟩ := collision_collar hk hd hQ hm ξ hR
  refine ⟨r,hr,?_⟩
  filter_upwards [hc] with t ht γ hγ ρ hρ
  obtain ⟨hs,hl⟩ := ht γ hγ
  obtain ⟨hdv,hinc⟩ := he t γ hγ L (fun s h => (hs _ h).le)
  have hstart : ‖γ 0-ξ‖ < ρ := by rw [hγ.1 _ le_rfl]; linarith [norm_nonneg (t-ξ),hρ.1]
  have hend := hρ.2.trans_lt (hl _ le_rfl)
  obtain ⟨c,hc,heq⟩ := intermediate_value_Icc hL.le
    (hγ.2.1.sub continuous_const).norm.continuousOn (show ρ ∈ Icc ‖γ 0-ξ‖ ‖γ L-ξ‖ from
      ⟨hstart.le,hend.le⟩)
  change ‖γ c-ξ‖ = ρ at heq
  have hpos : 0 < c := hc.1.lt_of_ne (fun h => hstart.ne (by rw [h,heq]))
  have hgt := hρ.1.trans_eq heq.symm
  refine ⟨c,hpos,heq,hdv c hc hgt,?_,?_⟩
  · intro s hs'
    rcases le_total s 0 with h|h
    · rw [hγ.1 s h,← hγ.1 0 le_rfl]; exact hstart
    by_contra! hle
    exact hle.not_gt ((hinc s ⟨h,hs'.le.trans hc.2⟩ c hc hs' (hρ.1.trans_le hle)).trans_eq heq)
  · intro s hs'
    rcases le_total L s with h|h
    · exact hρ.2.trans_lt (hl _ h)
    exact heq.symm.trans_lt (hinc c hc s ⟨hpos.le.trans hs'.le,h⟩ hs' hgt)

end HeunSpectralTrees.Geometry
