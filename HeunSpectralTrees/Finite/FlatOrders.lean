module

public import HeunSpectralTrees.Finite.FlatIntegrals

@[expose] public section

/-! # Axis angles and the seam polygon for any positive flat lengths -/

namespace HeunSpectralTrees.Finite.Surface

open Selection LowRadial MeasureTheory Set Complex
open scoped Real ComplexConjugate

noncomputable section

variable {k : ℕ} {ℓ : Fin (k+1) → ℝ} (u : Surface ℓ) {a : ℂ}

theorem seams (a : ℂ) (i : Fin (k+1)) :
    u.seamValue a (i+1) - u.seamValue a i =
      -2*Complex.I*(↑(Real.sin (π/k)):ℂ)*u.axisValue a i := by
  rw [u.seam_eq,u.seam_eq,← mul_sub,u.d.moments u.fan,u.axis_eq,mul_left_comm]

theorem clockwise (ha : a ≠ 0) (h : Clockwise u.d.axisIntegral) : Clockwise (u.axisValue a) := by
  intro j
  rw [u.axis_eq,u.axis_eq,factor_orientation (u.common_ne ha)]
  exact h j

theorem turn_eq (ha : a ≠ 0) (j : Fin (k+1)) :
    turns (u.axisValue a) j = turns u.d.axisIntegral j := by
  rw [turns,u.axis_eq,u.axis_eq,mul_div_mul_left _ _ (u.common_ne ha)]
  rfl

theorem polygon (ha : a ≠ 0) (h : StrictPolygon (fun i => rayMoment (u.Γ i) 0)) :
    StrictPolygon (u.seamValue a) := by
  intro i j l hij hjl
  rw [u.seam_eq,u.seam_eq,u.seam_eq,← mul_sub,← mul_sub,factor_orientation (u.common_ne ha)]
  exact h _ _ _ hij hjl

/-- Low orders, including endpoint configurations with aligned tips. -/
theorem low (hk : k = 3 ∨ k = 4) (ha : a ≠ 0) :
    Clockwise (u.axisValue a) ∧ (∑ i, turns (u.axisValue a) i = 2*π) ∧
      StrictPolygon (u.seamValue a) := by
  obtain ⟨ho,ht,hs⟩ := u.d.low_physical u.fan u.equation hk
  refine ⟨u.clockwise ha ho,?_,u.polygon ha hs⟩
  simpa only [u.turn_eq ha] using ht

/-- High orders, including the uniform lower bound for each turn. -/
theorem high (hk : 5 ≤ k) (ha : a ≠ 0) :
    Clockwise (u.axisValue a) ∧ (∀ j, 1/100/((k:ℝ)+1) < turns (u.axisValue a) j) ∧
      (∑ i, turns (u.axisValue a) i = 2*π) ∧ StrictPolygon (u.seamValue a) := by
  obtain ⟨ho,hl,ht,hs⟩ := u.d.high_turns u.fan hk
  refine ⟨u.clockwise ha ho,fun j => ?_,?_,u.polygon ha hs⟩
  · rw [u.turn_eq ha]; exact hl j
  simp only [u.turn_eq ha,ht]

end
end HeunSpectralTrees.Finite.Surface
