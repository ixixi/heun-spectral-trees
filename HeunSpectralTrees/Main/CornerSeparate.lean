module

public import HeunSpectralTrees.Main.CornerGerm
import Mathlib.Tactic.Linarith

/-! # Distinct outgoing incidences meet only at their common vertex -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Periods Complex Filter Set
open scoped Topology

variable {ι : Type*} {F : ι → ℂ → ℂ} {t z : ℂ} {i j : ι}

theorem OnHalf.asymm (h : OnHalf F t i j z) : ¬OnHalf F t j i z := by
  intro h'
  have h₁ := h.2
  have h₂ := h'.2
  simp only [actionChart,sub_im] at h₁ h₂
  linarith

variable [Finite ι] {H : ℂ → ℝ}

theorem RegularCorner.unique_side (hr : RegularCorner F t)
    (hg : ∀ᶠ x in 𝓝 t, IsGreatest (range fun l ↦ (F l x).re) (H x)) :
    ∀ᶠ z in 𝓝 t, ∀ i j u v, IsSide F t i j → IsSide F t u v →
      OnHalf F t i j z → OnHalf F t u v z → i = u := by
  simp only [eventually_all]
  intro i j u v hs ht
  filter_upwards [hr.wins hs.1 hg,hr.wins ht.1 hg] with z h₁ h₂ hi hu
  have h := (h₁ hi).2 hs
  have h' := (h₂ hu).2 ht
  rcases (h' i).mp ((h i).mpr (.inl rfl)) with h₃|h₃
  · exact h₃
  subst v
  rcases (h' j).mp ((h j).mpr (.inr rfl)) with hj|hj
  · subst u
    exact (hi.asymm hu).elim
  · exact (hs.1 hj.symm).elim

end HeunSpectralTrees.Planar
