module

public import HeunSpectralTrees.Geometry.Count

/-! # Uniqueness from a prescribed departure direction -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ δ : ℝ → ℂ}

theorem IsShortestRay.exists_direction (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) :
    ∃ d ∈ departureDirections k (Q.eval t),
      Tendsto (fun s => unitDirection (γ s-t)) (𝓝[>] 0) (𝓝 d) ∧
      Tendsto (fun s => unitDirection (deriv γ s)) (𝓝[>] 0) (𝓝 d) := by
  obtain ⟨D,_,hl⟩ := ray_labels hk hd hQ hm hq
  exact ⟨_,hl ⟨γ,hγ⟩⟩

theorem IsShortestRay.eq_of_direction (hγ : IsShortestRay k Q t γ)
    (hδ : IsShortestRay k Q t δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) {d : ℂ}
    (h₁ : Tendsto (fun s => unitDirection (γ s-t)) (𝓝[>] 0) (𝓝 d))
    (h₂ : Tendsto (fun s => unitDirection (δ s-t)) (𝓝[>] 0) (𝓝 d)) :
    γ = δ := by
  obtain ⟨D,hD,hl⟩ := ray_labels hk hd hQ hm hq
  have h₃ : D ⟨γ,hγ⟩ = d := tendsto_nhds_unique (hl ⟨γ,hγ⟩).2.1 h₁
  have h₄ : D ⟨δ,hδ⟩ = d := tendsto_nhds_unique (hl ⟨δ,hδ⟩).2.1 h₂
  exact congrArg Subtype.val (hD (h₃.trans h₄.symm))

theorem not_isTie_of_direction (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) {d : ℂ}
    (h : ∀ γ, IsShortestRay k Q t γ →
      Tendsto (fun s => unitDirection (γ s-t)) (𝓝[>] 0) (𝓝 d)) :
    ¬ IsTie k Q t := by
  rintro ⟨γ,δ,hγ,hδ,hne⟩
  exact hne (hγ.eq_of_direction hδ hk hd hQ hm hq (h γ hγ) (h δ hδ))

end HeunSpectralTrees.Geometry
