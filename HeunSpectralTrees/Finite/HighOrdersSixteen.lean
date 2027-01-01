module

public import HeunSpectralTrees.Finite.Row4
public import HeunSpectralTrees.Finite.HighMeasured

@[expose] public section

/-! # The four-variable estimate and chart criterion for all orders at least sixteen -/

namespace HeunSpectralTrees.Finite.High

open scoped Real

variable {k : ℕ}

theorem order_16_31 (hk : 16 ≤ k) (hk' : k ≤ 31) : (constants 4).HasOrder k := by
  simp [Coefficients.HasOrder,constants,hk,hk']

theorem box_16_31 {p z D v : ℝ} (hk : 16 ≤ k) (hk' : k ≤ 31)
    (h : Domain k p z D v) :
    (Datum.mk k p z D v 4 h (order_16_31 hk hk')).Estimate :=
  Verified.initial Generated.row4_root

theorem verified_ge16 (hk : 16 ≤ k) :
    ∃ r : Fin 6, (constants r).HasOrder k ∧ Verified r (constants r).initial := by
  by_cases h : 32 ≤ k
  · exact ⟨5,last_order h,Generated.row5_root⟩
  exact ⟨4,order_16_31 hk (by omega),Generated.row4_root⟩

theorem high_ge16_of_measured {x : Sectors k} (hk : 16 ≤ k)
    {S I f : Fin (k+1) → ℂ}
    (hs : ∀ j, S (j+1)-S j = -2*Complex.I*(↑(Real.sin (π/k)) : ℂ)*I j)
    (hf : ∀ i, f i ≠ 0) (step : ∀ i, f (i+1) = f i*frameStep k)
    (h : Measured x S f) :
    Clockwise I ∧ (∀ j, 1/100/((k:ℝ)+1) < turns I j) ∧
      (∑ i, turns I i = 2*π) ∧ StrictPolygon S := by
  obtain ⟨_,hr,hv⟩ := verified_ge16 hk
  exact high_of_measured hr hv hs hf step h

end HeunSpectralTrees.Finite.High
