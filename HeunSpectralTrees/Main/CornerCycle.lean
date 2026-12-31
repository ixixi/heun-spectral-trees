module

public import HeunSpectralTrees.Main.CornerOrder
public import HeunSpectralTrees.Main.ArmChart
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Ordering a finite set of distinct directions by their principal arguments -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Complex Filter Set Polynomial
open scoped Topology Real

variable {d : ℕ}

def nextFin (i : Fin d) : Fin d :=
  if h : i.val+1 < d then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

def ForwardAngle (a : Fin d → ℝ) (i j : Fin d) : ℝ :=
  if i < j then a j - a i else (a j + 2*π) - a i

theorem forward_bounds {a : Fin d → ℝ} (ha : StrictMono a) (hb : ∀ i, a i ∈ Ioc (-π) π)
    {i j : Fin d} (hne : i ≠ j) : ForwardAngle a i j ∈ Ioo 0 (2*π) := by
  unfold ForwardAngle
  rcases lt_or_gt_of_ne hne with h|h
  · rw [ite_eq_left h]
    exact ⟨sub_pos.mpr (ha h),by linarith [(hb i).1,(hb j).2]⟩
  rw [ite_eq_right h.not_gt]
  exact ⟨by linarith [(hb j).1,(hb i).2],by linarith [ha h]⟩

theorem nextFin_ne (hd : 1 < d) (i : Fin d) : i ≠ nextFin i := by
  unfold nextFin
  split <;> intro h <;> have := congrArg Fin.val h <;> simp at this; omega

theorem next_first {a : Fin d → ℝ} (ha : StrictMono a) (hb : ∀ i, a i ∈ Ioc (-π) π)
    {i j : Fin d} (_hi : j ≠ i) (hj : j ≠ nextFin i) :
    ForwardAngle a i (nextFin i) < ForwardAngle a i j := by
  unfold nextFin at *
  split at *
  · rename_i h
    let l : Fin d := ⟨i.val+1,h⟩
    rw [dite_eq_left h,ForwardAngle,ite_eq_left (show i < l from Nat.lt_succ_self _),ForwardAngle]
    split
    · linarith [ha (show l < j by apply lt_of_le_of_ne _ hj.symm; change i.val+1 ≤ j.val;omega)]
    · linarith [(hb l).2,(hb j).1]
  · rename_i h
    let l : Fin d := ⟨0,by omega⟩
    rw [dite_eq_right h,ForwardAngle,ite_eq_right (show ¬i < l by unfold l;omega),ForwardAngle,ite_eq_right (by omega)]
    linarith [ha (show l < j by apply lt_of_le_of_ne _ hj.symm;exact Nat.zero_le _)]

def turnTable (a : Fin d → ℝ) (j : ℕ) : ℝ :=
  if h : j < d then a ⟨j,h⟩ / (2*π) else 0

theorem turnTable_difference (hd : 1 < d) (a : Fin d → ℝ) (i : Fin d) :
    turnLift d (turnTable a) (i.val+1) - turnLift d (turnTable a) i.val =
      ForwardAngle a i (nextFin i) / (2*π) := by
  have hi := i.isLt
  have h0 : 0 < d := by omega
  by_cases h : i.val+1 < d
  · simp only [turnLift,turnTable,nextFin,ForwardAngle,hi,h,ite_true,dite_true,Fin.eta]
    rw [ite_eq_left (show i < (⟨i.val+1,h⟩:Fin d) from Nat.lt_succ_self _),sub_div]
  · simp only [turnLift,turnTable,nextFin,ForwardAngle,hi,h,h0,ite_true,dite_true,ite_false,dite_false,Fin.eta]
    rw [ite_eq_right (show ¬ i < (⟨0,h0⟩:Fin d) by omega),sub_div,add_div,div_self (by positivity)]

theorem forward_argument (x : Fin d → ℂ) (hx : ∀ i, ‖x i‖ = 1)
    (ha : StrictMono (fun i ↦ arg (x i))) {i j : Fin d} (hij : i ≠ j) :
    gapAngle (x i) (x j) = ForwardAngle (fun i ↦ arg (x i)) i j := by
  have hn : x i ≠ x j := fun h ↦ hij (ha.injective (congrArg arg h))
  refine phase_inj_of_Ioo (gapAngle_bounds (hx i) (hx j) hn)
    (forward_bounds ha (fun l ↦ ⟨neg_pi_lt_arg _,arg_le_pi _⟩) hij) ?_
  rw [gapAngle_phase (hx i) (hx j),ForwardAngle]
  split <;> simp only [phase_sub,Energy.phase_turn,unit_phase (hx _)]

end HeunSpectralTrees.Planar
