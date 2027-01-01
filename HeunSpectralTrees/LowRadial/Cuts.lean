module

public import HeunSpectralTrees.LowRadial.Cyclic

@[expose] public section

/-! # Replacing two adjacent edges in a cyclic array -/

namespace HeunSpectralTrees.LowRadial
open HeunSpectralTrees.Finite.Low
noncomputable section

variable {k : ℕ} {V : Fin (k+1) → ℂ}

def leftEdge (k : ℕ) (forward : Bool) (v w : ℂ) :=
  if forward then phase k 2 * w else (1-(phase k 2)⁻¹)*v+w

def rightEdge (k : ℕ) (forward : Bool) (v w : ℂ) :=
  if forward then v+(1-phase k 2)*w else (phase k 2)⁻¹*v

def moveAt (forward : Bool) (i : Fin (k+1)) (V : Fin (k+1) → ℂ) (r : Fin (k+1)) : ℂ :=
  if r = i then leftEdge k forward (V i) (V (i+1))
  else if r = i+1 then rightEdge k forward (V i) (V (i+1)) else V r

theorem move_head (f : Bool) (i : Fin (k+1)) (V : Fin (k+1) → ℂ) :
    moveAt f i V (i+0) = leftEdge k f (V i) (V (i+1)) := by simp [moveAt]

theorem move_second (hk : 0 < k) (f : Bool) (i : Fin (k+1)) (V : Fin (k+1) → ℂ) :
    moveAt f i V (i+1) = rightEdge k f (V i) (V (i+1)) := by
  have h : i+1 ≠ i := by
    intro e
    have h1 : (1 : Fin (k+1)) = 0 := add_left_cancel (e.trans (add_zero i).symm)
    have he := congrArg Fin.val h1
    simp only [Fin.val_one', Fin.val_zero,Nat.mod_eq_of_lt (show 1 < k+1 by omega)] at he
    contradiction
  rw [moveAt,ite_eq_right h,ite_eq_left rfl]

theorem move_tail {d : ℕ} (f : Bool) (i : Fin (d+2)) (V : Fin (d+2) → ℂ) :
    (fun j : Fin d => moveAt f i V (i+j.succ.succ)) =
      (fun j : Fin d => V (i+j.succ.succ)) := by
  funext j
  have h : i+j.succ.succ ≠ i := by
    intro e
    exact (Fin.succ_ne_zero _) (add_left_cancel (e.trans (add_zero i).symm))
  have h' : i+j.succ.succ ≠ i+1 := by
    intro e
    have he := add_left_cancel e
    rw [← Fin.succ_zero_eq_one] at he
    exact (Fin.succ_ne_zero _) (Fin.succ_injective _ he)
  rw [moveAt,ite_eq_right h,ite_eq_right h']

theorem ClosedArea.move (h : ClosedArea V) (hk : 0 < k) (f : Bool) (i : Fin (k+1)) :
    ClosedArea (moveAt f i V) := by
  suffices hc : ClosedArea (fun j => moveAt f i V (i+j)) by
    simpa only [add_neg_cancel_left] using hc.rotate (-i)
  have ht := h.rotate i
  cases k with
  | zero => omega
  | succ d =>
    unfold ClosedArea at ht ⊢
    rw [List.ofFn_succ,List.ofFn_succ,Fin.succ_zero_eq_one,add_zero] at ht
    rw [List.ofFn_succ,List.ofFn_succ,Fin.succ_zero_eq_one,move_head,move_second hk,move_tail]
    simp only [List.sum_cons,← add_assoc] at ht ⊢
    cases f
    · simp only [leftEdge,rightEdge,Bool.false_eq_true,ite_false,(cuts_sum _ _ _).2,
        cuts_inverse_area]
      exact ht
    · simp only [leftEdge,rightEdge,ite_true,(cuts_sum _ _ _).1,cuts_forward_area]
      exact ht

end
end HeunSpectralTrees.LowRadial
