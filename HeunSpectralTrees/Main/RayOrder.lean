module

public import HeunSpectralTrees.Main.RaySector
import Mathlib.Tactic.Linarith

/-! # Successors for a finite family of lifted directions -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Set
open scoped Real
variable {ι : Type*} {i j : ι} {a : ι → ℝ}

structure OrderedAngles (a : ι → ℝ) : Prop where
  inj : Function.Injective a
  narrow : ∀ i j, a i - a j < 2*π

structure Follows (a : ι → ℝ) (i j : ι) : Prop where
  lt : a i < a j
  between : ∀ m, a i < a m → a m < a j → False

theorem OrderedAngles.step (ha : OrderedAngles a) (h : Follows a i j) :
    Adjacent (fun m => if a m < a i then a m + 2*π else a m) i j := by
  have hij := h.lt
  constructor
  · simp only [ite_eq_right (not_lt.mpr hij.le),ite_eq_right (lt_irrefl _)]
    exact ⟨sub_pos.mpr hij,ha.narrow _ _⟩
  · intro m hi hj
    simp only [ite_eq_right (not_lt.mpr hij.le),ite_eq_right (lt_irrefl _)]
    split
    · rename_i hm
      have he := ha.narrow j m
      constructor <;> constructor <;> linarith
    · rename_i hm
      have hm' := lt_of_le_of_ne (not_lt.mp hm) (Ne.symm (ha.inj.ne hi))
      have hh := lt_of_le_of_ne (not_lt.mp (h.between m hm')) (Ne.symm (ha.inj.ne hj))
      exact ⟨⟨sub_pos.mpr hh,ha.narrow _ _⟩,⟨sub_pos.mpr hm',ha.narrow _ _⟩⟩

theorem OrderedAngles.closing (ha : OrderedAngles a)
    (h1 : ∀ m, a i ≤ a m) (h2 : ∀ m, a m ≤ a j) (hne : i ≠ j) :
    Adjacent (fun m => if a m < a j then a m + 2*π else a m) j i := by
  have hij := lt_of_le_of_ne (h1 j) (ha.inj.ne hne)
  constructor
  · simp only [ite_eq_left hij,ite_eq_right (lt_irrefl _)]
    constructor <;> linarith [ha.narrow j i]
  · intro m hj hi
    have hm := lt_of_le_of_ne (h2 m) (ha.inj.ne hj)
    have hm' := lt_of_le_of_ne (h1 m) (Ne.symm (ha.inj.ne hi))
    simp only [ite_eq_left hij,ite_eq_right (lt_irrefl _),ite_eq_left hm]
    constructor <;> constructor <;> linarith [ha.narrow m i,ha.narrow j m]

variable [Fintype ι]

theorem OrderedAngles.propagate (ha : OrderedAngles a) (h1 : ∀ m, a i ≤ a m)
    (P : ι → Prop) (hi : P i) (step : ∀ u v, Follows a u v → P u → P v) :
    ∀ m, P m := by
  classical
  by_contra! h
  obtain ⟨m,hm⟩ := h
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => ¬ P j) a
    ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
  have hv' := (Finset.mem_filter.mp hv).2
  have hiv : a i < a v := lt_of_le_of_ne (h1 v) (ha.inj.ne (by rintro rfl; contradiction))
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => a j < a v) a
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hiv⟩⟩
  have huv := (Finset.mem_filter.mp hu).2
  apply hv'
  apply step u v
  · exact ⟨huv,fun j hj hj' => (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩)).not_gt hj⟩
  · by_contra hp
    exact huv.not_ge (hmin u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))

end HeunSpectralTrees.Energy
