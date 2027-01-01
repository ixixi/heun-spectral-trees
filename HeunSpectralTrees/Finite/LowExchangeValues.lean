module

public import HeunSpectralTrees.Finite.LowMeasureBank

@[expose] public section

/-! # Solving for the five moments after an exchange -/

namespace HeunSpectralTrees.Finite.Low.Five

open LowRadial LowContact LowContact.Motion LowContact.Motion.Broken Set Complex
open scoped Real ComplexConjugate

noncomputable section
variable {q : ListOfLogs} {b : Bool} {i : Label}

/-- Undoing one quarter-turn. -/
theorem back_step (b : Bool) (i : Label) (q : ListOfLogs) (j : Label) (hj : j < 4) :
    multiplier b i q j = I * multiplier b i q (j+1) := by
  rw [multiplier_step _ _ _ _ hj,← mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul]

theorem multipliers (b : Bool) (i : Label) (q : ListOfLogs) :
    let f := multiplier b i q
    f 0 = -f 2 ∧ f 1 = I*f 2 ∧ f 3 = -I*f 2 ∧ f 4 = -f 2 := by
  let f := multiplier b i q
  have h₀ : f 0 = I*f 1 := back_step b i q 0 (by decide)
  have h₁ : f 1 = I*f 2 := back_step b i q 1 (by decide)
  have h₃ : f 3 = -I*f 2 := multiplier_step b i q 2 (by decide)
  have h₄ : f 4 = -I*f 3 := multiplier_step b i q 3 (by decide)
  refine ⟨?_,h₁,h₃,?_⟩
  · exact h₀.trans (by rw [h₁,← mul_assoc,I_mul_I,neg_one_mul])
  exact h₄.trans (by rw [h₃,← mul_assoc,neg_mul_neg,I_mul_I,neg_one_mul])

theorem straight (h : Good q) (v : Label) (hv : v = 0 ∨ v = 1 ∨ v = 4) :
    view b (Acts 4 (some (b,i)) (radialVector q 0) (index b i v)) =
      multiplier b i q v * value b i q v := by
  have hn : ∀ (b : Bool) (i v : Label), (v = 0 ∨ v = 1 ∨ v = 4) →
      index b i v ≠ i ∧ index b i v ≠ i+1 := by decide +kernel
  rw [Acts,moveAt,ite_eq_right (hn b i v hv).1,ite_eq_right (hn b i v hv).2,value_scaled h]

theorem switched (b : Bool) (i : Label) (V : Label → ℂ) :
    view b (Acts 4 (some (b,i)) V (index b i 2)) = I*view b (V (index b i 3)) ∧
    view b (Acts 4 (some (b,i)) V (index b i 3)) =
      view b (V (index b i 2)) + (1-I)*view b (V (index b i 3)) := by
  have hn := next_ne (k := 4) (by decide) i
  rw [(index_eq b i).1,(index_eq b i).2]
  cases b <;> simp only [Bool.false_eq_true,Acts,moveAt,
    ↓reduceIte,hn,leftEdge,rightEdge,phase_i,map_add,map_mul,map_sub,
    map_neg,map_one,inv_I,view_true,view_false,conj_I,neg_neg] <;> simp [add_comm]

end
end HeunSpectralTrees.Finite.Low.Five
