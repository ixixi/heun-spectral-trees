module

public import HeunSpectralTrees.Finite.Row3
public import HeunSpectralTrees.Finite.HighOrdersEight
public import HeunSpectralTrees.Finite.HighOrdersSixteen
public import HeunSpectralTrees.Finite.HighAtlas

@[expose] public section

/-! # The four-variable estimate and developing strips in orders at least eight -/

namespace HeunSpectralTrees.Finite.High

open scoped Real

variable {k : ℕ}

theorem order_11_15 (hk : 11 ≤ k) (hk' : k ≤ 15) : (constants 3).HasOrder k := by
  simp [Coefficients.HasOrder,constants,hk,hk']

theorem box_11_15 {p z D v : ℝ} (hk : 11 ≤ k) (hk' : k ≤ 15)
    (h : Domain k p z D v) :
    (Datum.mk k p z D v 3 h (order_11_15 hk hk')).Estimate :=
  Verified.initial Generated.row3_root

theorem verified_ge8 (hk : 8 ≤ k) :
    ∃ r : Fin 6, (constants r).HasOrder k ∧ Verified r (constants r).initial := by
  by_cases h : 16 ≤ k
  · exact verified_ge16 h
  by_cases h' : 11 ≤ k
  · exact ⟨3,order_11_15 h' (by omega),Generated.row3_root⟩
  exact ⟨2,order_8_10 hk (by omega),Generated.row2_root⟩

theorem high_ge8_of_atlas (hk : 8 ≤ k)
    {r : Radii k} {F : Fin (k+1) → ℂ → ℂ} {a : ℂ} {I : Fin (k+1) → ℂ}
    (h : Atlas r F a)
    (hs : ∀ j, stripSeams r F (j+1)-stripSeams r F j =
      -2*Complex.I*(↑(Real.sin (π/k)) : ℂ)*I j) :
    Clockwise I ∧ (∀ j, 1/100/((k:ℝ)+1) < turns I j) ∧
      (∑ i, turns I i = 2*π) ∧ StrictPolygon (stripSeams r F) := by
  obtain ⟨_,hr,hv⟩ := verified_ge8 hk
  exact high_of_atlas hr hv h hs

end HeunSpectralTrees.Finite.High
