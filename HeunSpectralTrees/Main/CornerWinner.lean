module

public import HeunSpectralTrees.Main.CornerField
public import HeunSpectralTrees.Main.CornerOrder

/-! # The maximizing pair and the two actual rays on an open half-arc -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Periods Complex Filter Set Transfer Selection Polynomial
open scoped Topology Real
variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {F : LocalRay k Q t → ℂ → ℂ}

theorem eq_height_of_terminal (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) {γ : ℝ → ℂ}
    (hr : IsShortestRay k Q t γ) (he : exp z = terminalCoefficient γ) :
    z.re = metricHeight k Q t := by
  apply Real.exp_injective
  rw [← norm_exp, he, hr.terminal_norm hk hd hQ hm]

theorem SideField.tie (hF : SideField k Q t F)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    ∀ᶠ z in 𝓝 t, IsTie k Q z ↔ ∃ i j, i ≠ j ∧
      (F i z).re = metricHeight k Q z ∧ (F j z).re = metricHeight k Q z := by
  filter_upwards [hF.inj,hF.realize,hF.cover] with z hi hr hc
  constructor
  · rintro ⟨γ,δ,hγ,hδ,hne⟩
    obtain ⟨i,hi⟩ := hc _ hγ
    obtain ⟨j,hj⟩ := hc _ hδ
    refine ⟨i,j,?_,eq_height_of_terminal hk hd hQ hm hγ hi,eq_height_of_terminal hk hd hQ hm hδ hj⟩
    rintro rfl
    exact hne (hγ.eq_of_terminal hδ hk hd hQ hm (congrArg unitDirection (hi.symm.trans hj)))
  · rintro ⟨i,j,hne,h₁,h₂⟩
    obtain ⟨γ,hγ,he⟩ := hr i h₁
    obtain ⟨δ,hδ,he'⟩ := hr j h₂
    exact ⟨γ,δ,hγ,hδ,fun h ↦ hne (hi (he.trans ((congrArg terminalCoefficient h).trans he'.symm)))⟩

variable [Finite (LocalRay k Q t)]

theorem SideField.pair (hF : SideField k Q t F)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hr : RegularCorner F t)
    {i j : LocalRay k Q t} (hs : IsSide F t i j) :
    ∀ᶠ z in 𝓝 t, OnHalf F t i j z →
      ∃ γ δ, IsShortestRay k Q z γ ∧ IsShortestRay k Q z δ ∧
      exp (F i z) = terminalCoefficient γ ∧ exp (F j z) = terminalCoefficient δ ∧
      ∀ η, IsShortestRay k Q z η → η = γ ∨ η = δ := by
  filter_upwards [hr.wins hs.1 hF.height,hF.realize,hF.cover] with z hw hh hc ho
  have hu := (hw ho).2 hs
  obtain ⟨γ,hγ,he⟩ := hh i ((hu i).mpr (.inl rfl))
  obtain ⟨δ,hδ,he'⟩ := hh j ((hu j).mpr (.inr rfl))
  refine ⟨γ,δ,hγ,hδ,he,he',?_⟩
  intro η hη
  obtain ⟨l,hl⟩ := hc _ hη
  rcases (hu l).mp (eq_height_of_terminal hk hd hQ hm hη hl) with rfl|rfl
  · exact Or.inl (hη.eq_of_terminal hγ hk hd hQ hm (congrArg unitDirection (hl.symm.trans he)))
  · exact Or.inr (hη.eq_of_terminal hδ hk hd hQ hm (congrArg unitDirection (hl.symm.trans he')))

end HeunSpectralTrees.Planar
