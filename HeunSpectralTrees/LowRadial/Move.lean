module

public import HeunSpectralTrees.LowRadial.Cuts

@[expose] public section

/-! # Analyticity and the change of starting label for an exchanged array -/

namespace HeunSpectralTrees.LowRadial
open HeunSpectralTrees.Finite HeunSpectralTrees.Finite.Low
noncomputable section

variable {k : ℕ} {V : Fin (k+1) → ℂ} {R : (Fin (k+1) → ℂ) → Fin (k+1) → ℂ}

def change (f : Bool) (i : Fin (k+1)) (R : (Fin (k+1) → ℂ) → Fin (k+1) → ℂ) :=
  fun Q => moveAt f i (R Q)

theorem ContinuousPeriods.move (h : ContinuousPeriods R) (f : Bool) (i : Fin (k+1)) :
    ContinuousPeriods (change f i R) := by
  intro j
  by_cases hi : j = i
  · simp only [change,moveAt,ite_eq_left hi,leftEdge]
    cases f
    · exact (continuousOn_const.mul (h _)).add (h _)
    · exact continuousOn_const.mul (h _)
  by_cases hj : j = i+1
  · simp only [change,moveAt,ite_eq_right hi,ite_eq_left hj,rightEdge]
    cases f
    · exact continuousOn_const.mul (h _)
    · exact (h _).add (continuousOn_const.mul (h _))
  · simp only [change,moveAt,ite_eq_right hi,ite_eq_right hj]
    exact h _

theorem SmoothPeriods.move (h : SmoothPeriods R) (f : Bool) (i : Fin (k+1)) :
    SmoothPeriods (change f i R) := by
  intro j
  by_cases hi : j = i
  · simp only [change,moveAt,ite_eq_left hi,leftEdge]
    cases f
    · exact (differentiableOn_const _ |>.mul (h _)).add (h _)
    · exact (differentiableOn_const _).mul (h _)
  by_cases hj : j = i+1
  · simp only [change,moveAt,ite_eq_right hi,ite_eq_left hj,rightEdge]
    cases f
    · exact (differentiableOn_const _).mul (h _)
    · exact (h _).add ((differentiableOn_const _).mul (h _))
  · simp only [change,moveAt,ite_eq_right hi,ite_eq_right hj]
    exact h _

def indexMove (f : Bool) (i : Fin (k+1)) : Move :=
  if f then Move.forward i.val else Move.inverse i.val

theorem indexMove_legal (hk : k = 4) (f : Bool) (i : Fin (k+1)) :
    (indexMove f i).Legal k := by
  cases f <;> exact ⟨hk,i.isLt⟩

theorem move_formula (hk : 0 < k) {s : Fin (k+1)} {a : ℂ} {v : ℕ → ℂ}
    (h : ∀ j : Fin (k+1), V (s+j) = a*v j.val) (f : Bool) (i j : Fin (k+1)) :
    moveAt f (s+i) V (s+j) = a*exchange k v (indexMove f i) j.val := by
  have hn : adjacent k i.val = (i+1).val := (cyclic_next hk i).symm
  cases f <;> simp only [moveAt,leftEdge,rightEdge,indexMove,Bool.false_eq_true,ite_false,
    ite_true,exchange,hn,add_assoc,h,add_right_inj,Fin.val_inj] <;>
    split_ifs <;> ring

end
end HeunSpectralTrees.LowRadial
