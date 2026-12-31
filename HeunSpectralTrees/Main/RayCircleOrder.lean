module

public import HeunSpectralTrees.Main.RayOrder
import Mathlib.Tactic.Ring

/-! # Gaps before and after returning to the first direction -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Set
open scoped Real
variable {ι : Type*} {i j : ι} {a : ι → ℝ}

def forwardGap (a : ι → ℝ) (i j : ι) : ℝ :=
  if a i ≤ a j then a j - a i else a j - a i + 2*π

structure NextAngle (a : ι → ℝ) (i j : ι) : Prop where
  adj : Adjacent (fun m => if a m < a i then a m + 2*π else a m) i j
  turn : forwardGap a j i + forwardGap a i j = 2*π
  add : ∀ m, m ≠ j → forwardGap a m i + forwardGap a i j = forwardGap a m j

theorem OrderedAngles.next_of_step (ha : OrderedAngles a) (h : Follows a i j) :
    NextAngle a i j := by
  have hij := h.lt
  refine ⟨ha.step h,?_,?_⟩
  · simp only [forwardGap,ite_eq_left hij.le,ite_eq_right hij.not_ge];ring
  intro m hm
  unfold forwardGap
  rw [ite_eq_left hij.le]
  by_cases hx : a m ≤ a i
  · rw [ite_eq_left hx,ite_eq_left (hx.trans hij.le)]
    ring
  · have hh : a j < a m :=
      lt_of_le_of_ne (not_lt.mp (h.between m (not_le.mp hx))) (Ne.symm (ha.inj.ne hm))
    rw [ite_eq_right hx,ite_eq_right hh.not_ge]
    ring

theorem OrderedAngles.next_of_close (ha : OrderedAngles a)
    (h1 : ∀ m, a i ≤ a m) (h2 : ∀ m, a m ≤ a j) (hne : i ≠ j) :
    NextAngle a j i := by
  have hij := lt_of_le_of_ne (h1 j) (ha.inj.ne hne)
  refine ⟨ha.closing h1 h2 hne,?_,?_⟩
  · simp only [forwardGap,ite_eq_left hij.le,ite_eq_right hij.not_ge];ring
  intro m hm
  have hm' := lt_of_le_of_ne (h1 m) (Ne.symm (ha.inj.ne hm))
  rw [forwardGap,forwardGap,forwardGap,ite_eq_left (h2 m),ite_eq_right hij.not_ge,
    ite_eq_right hm'.not_ge]
  ring

end HeunSpectralTrees.Energy
