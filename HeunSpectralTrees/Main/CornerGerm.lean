module

public import HeunSpectralTrees.Main.CornerSide

/-! # The local tie set is the disjoint union of the open sides and the vertex -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Periods Complex Filter Set
open scoped Topology

variable {ι : Type*} [Finite ι] {F : ι → ℂ → ℂ} {t z : ℂ}
    {i j : ι} {H : ℂ → ℝ}

theorem RegularCorner.wins (hr : RegularCorner F t) (hij : i ≠ j)
    (hg : ∀ᶠ x in 𝓝 t, IsGreatest (range fun l ↦ (F l x).re) (H x)) :
    ∀ᶠ z in 𝓝 t, OnHalf F t i j z →
      ((F i z).re = H z ↔ IsSide F t i j) ∧
      (IsSide F t i j → ∀ l, (F l z).re = H z ↔ l = i ∨ l = j) := by
  filter_upwards [hr.side_test hij,hg] with z hh hz he
  obtain ⟨h₁,h₂⟩ := hh he
  have h₃ : (F i z).re = H z ↔ IsSide F t i j := by
    rw [← h₁]
    constructor
    · intro h l
      rw [h]
      exact hz.2 (mem_range_self l)
    · intro h
      obtain ⟨l,hl⟩ := hz.1
      exact le_antisymm (hz.2 (mem_range_self i)) (hl ▸ h l)
  exact ⟨h₃,fun h l ↦ by rw [← h₃.mpr h,h₂ h]⟩

theorem RegularCorner.local_description (hr : RegularCorner F t)
    (hg : ∀ᶠ x in 𝓝 t, IsGreatest (range fun l ↦ (F l x).re) (H x)) :
    ∀ᶠ z in 𝓝[≠] t,
      (∃ i j, i ≠ j ∧ (F i z).re = H z ∧ (F j z).re = H z) ↔
        ∃ i j, IsSide F t i j ∧ OnHalf F t i j z := by
  have ha : ∀ᶠ z in 𝓝[≠] t, ∀ i j, i ≠ j →
      (OnHalf F t i j z → ((F i z).re = H z ↔ IsSide F t i j)) ∧
      ((F i z).re = (F j z).re → OnHalf F t i j z ∨ OnHalf F t j i z) := by
    simp only [eventually_all]
    intro i j hij
    filter_upwards [(hr.wins hij hg).filter_mono nhdsWithin_le_nhds,
      hr.outgoing hij] with z hz ho
    exact ⟨fun h ↦ (hz h).1,ho⟩
  filter_upwards [ha] with z hz
  constructor
  · rintro ⟨i,j,hij,hi,hj⟩
    rcases (hz i j hij).2 (hi.trans hj.symm) with h|h
    · exact ⟨i,j,((hz i j hij).1 h).mp hi,h⟩
    · exact ⟨j,i,((hz j i hij.symm).1 h).mp hj,h⟩
  · rintro ⟨i,j,hij,h⟩
    have hi := ((hz i j hij.1).1 h).mpr hij
    exact ⟨i,j,hij.1,hi,(h.equal hr).symm.trans hi⟩
end HeunSpectralTrees.Planar
