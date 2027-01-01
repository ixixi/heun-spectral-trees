module

public import HeunSpectralTrees.LowRadial.Boundary
public import HeunSpectralTrees.LowRadial.Reindex
public import HeunSpectralTrees.Finite.LowExchange
public import Mathlib.Data.List.Rotate

@[expose] public section

/-! # Passing from one oriented closed boundary to each adjacent pair -/

namespace HeunSpectralTrees.LowRadial
open HeunSpectralTrees.Finite HeunSpectralTrees.Finite.Low
noncomputable section

variable {k : ℕ} {R : (Fin (k+1) → ℂ) → Fin (k+1) → ℂ}

def ClosedArea (V : Fin (k+1) → ℂ) :=
  (List.ofFn V).sum = 0 ∧ 0 < area k (List.ofFn V)

theorem periods_rotate (V : Fin (k+1) → ℂ) (i : Fin (k+1)) :
    List.ofFn (fun j => V (i+j)) = (List.ofFn V).rotate i.val := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  rw [List.getElem_rotate,List.getElem_ofFn,List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp only [Fin.val_add,List.length_ofFn]
  rw [Nat.add_comm]

theorem ClosedArea.rotate {V : Fin (k+1) → ℂ} (h : ClosedArea V) (i : Fin (k+1)) :
    ClosedArea (fun j => V (i+j)) := by
  have ht := List.take_append_drop i.val (List.ofFn V)
  have ha := area_cyclic k ((List.ofFn V).take i.val) ((List.ofFn V).drop i.val)
    (by rw [ht]; exact h.1)
  unfold ClosedArea
  rw [periods_rotate,List.rotate_eq_drop_append_take (by simp),ha,ht]
  refine ⟨?_,h.2⟩
  rw [List.sum_append,add_comm,← List.sum_append,ht]
  exact h.1

theorem areaLists_of_closed (hk : k = 3 ∨ k = 4)
    (h : ∀ P, Good P → ClosedArea (R P)) : AreaLists R := by
  intro P hp i
  have hv := (h P hp).rotate i
  cases k with
  | zero => omega
  | succ k =>
    unfold ClosedArea at hv
    have hl := List.length_ofFn (f := fun j => R P (i+j))
    rw [List.ofFn_succ,List.ofFn_succ] at hv hl
    simp only [Fin.succ_zero_eq_one,add_zero] at hv hl
    exact ⟨_,hl,hv⟩

theorem angular_closed (hk : k = 3 ∨ k = 4) (hc : ContinuousPeriods R)
    (hd : SmoothPeriods R) (ha : ∀ P, Good P → ClosedArea (R P))
    (hv : ∀ P, Good P → Vertex P → TwoRays (R P))
    (Q) (hQ : Good Q) : Clockwise (R Q) :=
  angular_finite hk hc hd (areaLists_of_closed hk ha) hv Q hQ

theorem angular_rays (hk : k = 3 ∨ k = 4) (hc : ContinuousPeriods R)
    (hd : SmoothPeriods R) (ha : ∀ P, Good P → ClosedArea (R P))
    (hv : ∀ P, Good P → ∀ s m b, 1 ≤ m → m ≤ k → ‖b‖ = 1 →
      Rays P s m b → TwoRays (R P))
    (Q) (hQ : Good Q) : Clockwise (R Q) := by
  refine angular_closed hk hc hd ha ?_ Q hQ
  intro P hp h
  obtain ⟨s,m,b,hm,hm',hb,hr⟩ := vertex_rays h
  exact hv P hp s m b hm hm' hb hr

end
end HeunSpectralTrees.LowRadial
