module

public import HeunSpectralTrees.LowContact.Matched

@[expose] public section

/-! # The label weight through the last cyclic cut -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i : Fin (k+1)}

theorem next_weight (hk : 0 < k) (i : Fin (k+1)) (z : ℂ) :
    phaseWeight (i+1)*z = rephase k ((i.val:ℤ)+1) (winding i * z) := by
  rw [winding_eq]
  rcases i.le_last.eq_or_lt with h|h
  · rw [ite_eq_left h,h,Fin.last_add_one,phaseWeight,Fin.val_zero,Fin.val_last]
    have he := rephase_turn hk 0 z
    simpa only [zero_add,Nat.cast_zero,rephase] using he.symm
  rw [ite_eq_right h.ne,one_mul,phaseWeight,rephase]
  have he : (i+1).val=i.val+1 := Fin.val_add_one_of_lt h
  rw [he,Nat.cast_add,Nat.cast_one]

theorem weight_left (hk : 1 < k) (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (hr : (Q i).re < (Q (i+1)).re) (n : ℕ) :
    radialVector Q n = moveAt true i (radialVector (swapLog Q i) n) := by
  have ht : 0 < k := by omega
  let P := swapLog Q i
  have he := bypass_forward_pair k i.val
    (winding i * radialMoment P (i+1) n) (radialMoment P i n)
  dsimp only at he
  funext j
  by_cases hj : j=i
  · subst j
    rw [moveAt,ite_eq_left rfl,leftEdge,ite_eq_left rfl,radialVector,radialVector,
      moment_near ht hQ h hr,next_weight ht]
    exact congrArg Prod.fst he
  by_cases hj' : j=i+1
  · subst j
    rw [moveAt,ite_eq_right hj,ite_eq_left rfl,rightEdge,ite_eq_left rfl,
      radialVector,radialVector,radialVector,next_weight ht,next_weight ht,
      moment_forward hk hQ h hr,moment_near ht hQ h hr]
    exact congrArg Prod.snd he
  rw [moveAt,ite_eq_right hj,ite_eq_right hj',radialVector,radialVector,moment_other hQ h hj hj']

theorem weight_right (hk : 1 < k) (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (hr : (Q (i+1)).re < (Q i).re) (n : ℕ) :
    radialVector Q n = moveAt false i (radialVector (swapLog Q i) n) := by
  have ht : 0 < k := by omega
  let P := swapLog Q i
  have he := bypass_inverse_pair k i.val (radialMoment P i n)
    (winding i * radialMoment P (i+1) n)
  dsimp only at he
  obtain ⟨ha,hb⟩ := contact_reverse hk hQ h hr n
  funext j
  by_cases hj : j=i
  · subst j
    rw [moveAt,ite_eq_left rfl,leftEdge,ite_eq_right Bool.false_ne_true,radialVector,
      radialVector,radialVector,hb,next_weight ht]
    exact congrArg Prod.fst he
  by_cases hj' : j=i+1
  · subst j
    rw [moveAt,ite_eq_right hj,ite_eq_left rfl,rightEdge,ite_eq_right Bool.false_ne_true,
      radialVector,radialVector,next_weight ht,← ha]
    exact congrArg Prod.snd he
  rw [moveAt,ite_eq_right hj,ite_eq_right hj',radialVector,radialVector,moment_other hQ h hj hj']

end Broken
end HeunSpectralTrees.LowContact.Motion
