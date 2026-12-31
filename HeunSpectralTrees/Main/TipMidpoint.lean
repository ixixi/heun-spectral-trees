module

public import HeunSpectralTrees.Main.TipSort
public import HeunSpectralTrees.Main.TipAngles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The only directions with two different closest signed angles -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Complex Filter Set Polynomial
open scoped Topology Real
variable {k d : ℕ} {Q : ℂ[X]} {ξ v : ℂ}
    {Γ : Fin d ≃ LocalRay k Q ξ} {α β : ℕ → ℝ}
    {γ δ : ℝ → ℂ} {a b : ℝ}

theorem TipOrder.radius_le (h : TipOrder k Q ξ d Γ α β) (i : Fin d)
    (hγ : IsShortestRay k Q ξ γ)
    (he : initialDirection ξ γ = phase (tipMiddle α i) * phase a) :
    tipRadius α i ≤ |a| := by
  by_contra! hn
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hn
  rw [← phase_add] at he
  exact h.no_inside i ⟨by linarith [tip_left_eq α i],by linarith [tip_right_eq α i]⟩ hγ he.symm

theorem TipOrder.nearest_left (h : TipOrder k Q ξ d Γ α β) (i : Fin d) :
    TipNearest k Q ξ (phase (tipMiddle α i)) (Γ i).val (-tipRadius α i) := by
  obtain ⟨ha,hb⟩ := h.departures.radius i
  refine ⟨(Γ i).property,⟨by linarith,by linarith⟩,?_,?_⟩
  · rw [← phase_add,← sub_eq_add_neg,tip_left_eq,liftedAngle,h.initial]
  · intro δ hδ b _ he
    rw [abs_neg,abs_of_pos ha]
    exact h.radius_le i hδ he

theorem TipOrder.nearest_right (h : TipOrder k Q ξ d Γ α β) (i : Fin d) :
    TipNearest k Q ξ (phase (tipMiddle α i)) (Γ (nextFin i)).val (tipRadius α i) := by
  obtain ⟨ha,hb⟩ := h.departures.radius i
  refine ⟨(Γ (nextFin i)).property,⟨by linarith,hb⟩,?_,?_⟩
  · rw [← phase_add,tip_right_eq,liftedAngle,h.initial_next]
  · intro δ hδ b _ he
    rw [abs_of_pos ha]
    exact h.radius_le i hδ he

theorem TipNearest.abs_eq (hγ : TipNearest k Q ξ v γ a) (hδ : TipNearest k Q ξ v δ b) :
    |a| = |b| :=
  le_antisymm (hγ.2.2.2 _ hδ.1 _ hδ.2.1 hδ.2.2.1)
    (hδ.2.2.2 _ hγ.1 _ hγ.2.1 hγ.2.2.1)

theorem TipOrder.nearest_iff (h : TipOrder k Q ξ d Γ α β) (i : Fin d)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    TipNearest k Q ξ (phase (tipMiddle α i)) γ a ↔
      γ = (Γ i).val ∧ a = -tipRadius α i ∨
      γ = (Γ (nextFin i)).val ∧ a = tipRadius α i := by
  refine ⟨fun hh ↦ ?_,?_⟩
  · have hI {γ δ : ℝ → ℂ} (ha : TipNearest k Q ξ (phase (tipMiddle α i)) γ a)
        (hb : TipNearest k Q ξ (phase (tipMiddle α i)) δ a) : γ = δ := by
      exact congrArg Subtype.val ((initial_labels hk hd hQ hm ξ).1
        (a₁ := ⟨γ,ha.1⟩) (a₂ := ⟨δ,hb.1⟩) (ha.2.2.1.trans hb.2.2.1.symm))
    rcases abs_eq_abs.mp (hh.abs_eq (h.nearest_right i)) with he|he
    · exact Or.inr ⟨hI hh (he.symm ▸ h.nearest_right i),he⟩
    · exact Or.inl ⟨hI hh (he.symm ▸ h.nearest_left i),he⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h.nearest_left i
    · exact h.nearest_right i

end HeunSpectralTrees.Planar
