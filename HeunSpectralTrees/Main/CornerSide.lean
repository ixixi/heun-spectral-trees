module

public import HeunSpectralTrees.Main.CornerSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Only consecutive branches can meet along an outgoing half-arc -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Periods Complex Filter Set
open scoped Topology

variable {ι : Type*} {F : ι → ℂ → ℂ} {t z : ℂ} {i j : ι}

def IsSide (F : ι → ℂ → ℂ) (t : ℂ) (i j : ι) : Prop :=
  i ≠ j ∧ ∀ l, l ≠ i → l ≠ j →
    signedArea (deriv (F i) t) (deriv (F j) t) (deriv (F l) t) < 0

def OnHalf (F : ι → ℂ → ℂ) (t : ℂ) (i j : ι) (z : ℂ) : Prop :=
  (actionChart (F i) (F j) t z).re = 0 ∧ 0 < (actionChart (F i) (F j) t z).im

structure RegularCorner (F : ι → ℂ → ℂ) (t : ℂ) : Prop where
  analytic : ∀ i, AnalyticAt ℂ (F i) t
  common : ∀ i j, (F i t).re = (F j t).re
  distinct : Function.Injective fun i ↦ deriv (F i) t
  strict : ∀ i j l, i ≠ j → l ≠ i → l ≠ j →
    signedArea (deriv (F i) t) (deriv (F j) t) (deriv (F l) t) ≠ 0

theorem OnHalf.equal (h : OnHalf F t i j z) (hr : RegularCorner F t) :
    (F i z).re = (F j z).re := by
  have h₀ := h.1
  apply sub_eq_zero.mp; simpa [actionChart,hr.common i j] using h₀

theorem RegularCorner.outgoing (hr : RegularCorner F t) (hij : i ≠ j) :
    ∀ᶠ z in 𝓝[≠] t, (F i z).re = (F j z).re → OnHalf F t i j z ∨ OnHalf F t j i z := by
  obtain ⟨w,hw,_,_,hi⟩ := regular_action_chart (hr.analytic i) (hr.analytic j)
    (hr.distinct.ne hij)
  filter_upwards [hi.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzt he
  have h₀ : (actionChart (F i) (F j) t z).re = 0 := by simp [actionChart,he,hr.common i j]
  have h₁ : (actionChart (F i) (F j) t z).im ≠ 0 := by
    intro he'
    have hh : actionChart (F i) (F j) t z = 0 := Complex.ext h₀ he'
    rw [hh,hw] at hz
    exact hzt hz.symm
  rcases lt_or_gt_of_ne h₁ with h|h
  · right
    unfold OnHalf
    rw [show actionChart (F j) (F i) t z = -actionChart (F i) (F j) t z by
      unfold actionChart; abel,neg_re,neg_im,h₀]
    exact ⟨neg_zero,neg_pos.mpr h⟩
  · exact Or.inl ⟨h₀,h⟩

variable [Finite ι]

theorem RegularCorner.side_test (hr : RegularCorner F t) (hij : i ≠ j) :
    ∀ᶠ z in 𝓝 t, OnHalf F t i j z →
      ((∀ l, (F l z).re ≤ (F i z).re) ↔ IsSide F t i j) ∧
      (IsSide F t i j → ∀ l, (F l z).re = (F i z).re ↔ l = i ∨ l = j) := by
  have hall : ∀ᶠ z in 𝓝 t, ∀ l, l ≠ i → l ≠ j → OnHalf F t i j z →
      (F l z).re ≠ (F i z).re ∧ ((F l z).re < (F i z).re ↔
        signedArea (deriv (F i) t) (deriv (F j) t) (deriv (F l) t) < 0) := by
    simp only [eventually_all]
    intro l hi hj
    filter_upwards [compare_third (hr.analytic i) (hr.analytic j) (hr.analytic l)
      (hr.distinct.ne hij) (hr.common _ _) (hr.strict i j l hij hi hj)] with z hz h
    exact hz h.1 h.2
  filter_upwards [hall] with z hz hh
  refine ⟨⟨fun hu ↦ ⟨hij,?_⟩,?_⟩,?_⟩
  · intro l hi hj
    exact (hz l hi hj hh).2.mp (lt_of_le_of_ne (hu l) (hz l hi hj hh).1)
  · intro hs l
    by_cases hi : l = i
    · rw [hi]
    by_cases hj : l = j
    · rw [hj,hh.equal hr]
    exact ((hz l hi hj hh).2.mpr (hs.2 l hi hj)).le
  · intro _ l
    constructor
    · intro he
      by_contra! hn
      exact (hz l hn.1 hn.2 hh).1 he
    · rintro (rfl|rfl)
      · rfl
      · exact (hh.equal hr).symm

end HeunSpectralTrees.Planar
