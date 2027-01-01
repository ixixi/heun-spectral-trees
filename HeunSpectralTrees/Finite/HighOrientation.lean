module

public import HeunSpectralTrees.Finite.HighOrders
public import HeunSpectralTrees.Finite.PhysicalRealization
public import HeunSpectralTrees.Finite.PhysicalMoments

@[expose] public section

/-! # Unconditional orientation at a full tie in every order at least five -/

namespace HeunSpectralTrees.Finite

open High Selection Transfer
open scoped Real

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}

theorem Cycle.high_turns (d : Cycle Γ) (h : Fan X Γ) (hk : 5 ≤ k) :
    Clockwise d.axisIntegral ∧ (∀ j, 1/100/((k:ℝ)+1) < turns d.axisIntegral j) ∧
      (∑ i, turns d.axisIntegral i = 2*π) ∧ StrictPolygon (fun i => rayMoment (Γ i) 0) := by
  obtain ⟨_,hr,hv⟩ := verified_ge5 hk
  exact d.high h hk hr hv

theorem high_orientation (hk : 5 ≤ k) : FullOrientation k := by
  obtain ⟨_,hr,hv⟩ := verified_ge5 hk
  exact AdjacentCharts.orientation hk hr hv (adjacent_charts k)

end HeunSpectralTrees.Finite
