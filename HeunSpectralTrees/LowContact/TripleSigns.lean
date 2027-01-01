module

public import HeunSpectralTrees.LowContact.ThreeSigns

@[expose] public section

/-! # Recovering the outer value of the exchanged pair -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {Q : Pole → ℂ} {i : Pole}

theorem uncut_true (i : Pole) (v : Pole → ℂ) :
    v i = moveAt true i v (i+1) + (1+Complex.I)*moveAt true i v i := by
  rw [move_second (by decide),moveAt,ite_eq_left rfl,leftEdge,rightEdge,
    ite_eq_left rfl,ite_eq_left rfl,fourth_phase]
  linear_combination -(v (i+1))*Complex.I_sq

theorem uncut_false (i : Pole) (v : Pole → ℂ) :
    v (i+1) = moveAt false i v i + (1-Complex.I)*moveAt false i v (i+1) := by
  rw [move_second (by decide),moveAt,ite_eq_left rfl,leftEdge,rightEdge,
    ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true,fourth_phase,Complex.inv_I]
  linear_combination -(v i)*Complex.I_sq

theorem unchanged {b : Bool} (hp : Prescribed (some (b,i)) Q)
    (P : ℂ) :
    ∃ z : ℂ, ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
      moveAt b i (radialVector Q 0) i * P = a*z ∧
      moveAt b i (radialVector Q 0) (i+1) * P = c*z ∧
      ∀ j, j ≠ i → j ≠ i+1 → ∃ r : ℝ, 0 < r ∧ radialVector Q 0 j * P = r*z := by
  obtain ⟨C,_,h⟩ := hp
  change ∀ j, ∃ a : ℝ, 0 < a ∧ moveAt b i (radialVector Q 0) j = C*a at h
  obtain ⟨a,ha,h₁⟩ := h i
  obtain ⟨c,hc,h₂⟩ := h (i+1)
  refine ⟨C*P,a,c,ha,hc,by rw [h₁];ring,by rw [h₂];ring,fun j hj hj' => ?_⟩
  obtain ⟨r,hr,h₃⟩ := h j
  rw [moveAt,ite_eq_right hj,ite_eq_right hj'] at h₃
  exact ⟨r,hr,by rw [h₃];ring⟩

end Broken
end HeunSpectralTrees.LowContact.Motion
