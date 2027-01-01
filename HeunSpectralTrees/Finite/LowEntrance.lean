module

public import HeunSpectralTrees.Finite.LowMotion
public import HeunSpectralTrees.Finite.LowReturn
public import HeunSpectralTrees.LowContact.ThirdContact
public import HeunSpectralTrees.LowContact.FourthEntry

@[expose] public section

/-! # The third order and the entrance to the fourth-order crossing -/

namespace HeunSpectralTrees.Finite

open LowRadial LowContact.Motion LowContact.Motion.Broken Selection Set
open scoped Real

noncomputable section

theorem Low.Five.entrance : Low.Five.Entry := by
  intro q i b hq hg hz hn hp _
  rw [Low.Five.limitSum,Low.Five.width_two,hz,zero_div,mul_zero,zero_add,
    Low.Five.width,Low.Five.width,← mul_div_assoc,← add_div,div_lt_one Real.pi_pos]
  cases b
  · have he : ∀ i, Low.Five.edge false i 1 = i+1 ∧ Low.Five.edge false i 0 = i+2 := by
      decide +kernel
    rw [(he i).1,(he i).2]
    exact entry_right hq hg hp hz hn
  have he : ∀ i, Low.Five.edge true i 1 = i-1 ∧ Low.Five.edge true i 0 = i-2 := by
    decide +kernel
  rw [(he i).1,(he i).2]
  exact entry_left hq hg hp hz hn

theorem Low.contact_tests {k : ℕ} (hk : k = 3 ∨ k = 4)
    (hs : k = 4 → Low.SingleContact 4) (hr : k = 4 → Low.Five.Interior) :
    Low.SingleContact k ∧ Low.Returns k := by
  rcases hk with rfl|rfl
  · exact ⟨single_three,fun h => by contradiction⟩
  exact ⟨hs rfl,Low.Five.returns_four Low.Five.entrance (hr rfl)⟩

theorem Cycle.third_turns {Y : ℝ → Fin (3+1) → ℂ}
    {g : ℝ → Fin (3+1) → ℝ → ℂ} {r : ℝ → ℝ}
    {X : Fin (3+1) → ℂ} {Γ : Fin (3+1) → ℝ → ℂ}
    (d : Cycle Γ) (hf : Fan X Γ) (h : MovingAxes (lengths Γ) Y g)
    (hx : ∀ j, Y 0 j = Complex.exp (regular 3 j))
    (hc : ContinuousOn r unit) (hp : ∀ s ∈ core, 0 < r s)
    (hs : ∀ j, ∀ s ∈ core, g 0 j s = Y 0 j * (r s:ℂ))
    (he : g 1 = fun j s => d.axis j s / d.tips 0) :
    Clockwise d.axisIntegral ∧ (∑ i, turns d.axisIntegral i = 2*π) ∧
      StrictPolygon (fun i => rayMoment (Γ i) 0) :=
  d.low_turns hf (Or.inl rfl) h hx hc hp hs he single_three (fun e => by contradiction)

end
end HeunSpectralTrees.Finite
