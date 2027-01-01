module

public import HeunSpectralTrees.Finite.Row1
public import HeunSpectralTrees.Finite.HighOrdersEleven

@[expose] public section

/-! # The four-variable estimate and developing strips in orders at least six -/

namespace HeunSpectralTrees.Finite.High

open scoped Real

variable {k : ℕ}

theorem order_6_7 (hk : 6 ≤ k) (hk' : k ≤ 7) : (constants 1).HasOrder k := by
  simp [Coefficients.HasOrder,constants,hk,hk']

theorem box_6_7 {p z D v : ℝ} (hk : 6 ≤ k) (hk' : k ≤ 7)
    (h : Domain k p z D v) :
    (Datum.mk k p z D v 1 h (order_6_7 hk hk')).Estimate :=
  Verified.initial Generated.row1_root

theorem verified_ge6 (hk : 6 ≤ k) :
    ∃ r : Fin 6, (constants r).HasOrder k ∧ Verified r (constants r).initial := by
  by_cases h : 8 ≤ k
  · exact verified_ge8 h
  exact ⟨1,order_6_7 hk (by omega),Generated.row1_root⟩

theorem high_ge6_of_atlas (hk : 6 ≤ k)
    {r : Radii k} {F : Fin (k+1) → ℂ → ℂ} {a : ℂ} {I : Fin (k+1) → ℂ}
    (h : Atlas r F a)
    (hs : ∀ j, stripSeams r F (j+1)-stripSeams r F j =
      -2*Complex.I*(↑(Real.sin (π/k)) : ℂ)*I j) :
    Clockwise I ∧ (∀ j, 1/100/((k:ℝ)+1) < turns I j) ∧
      (∑ i, turns I i = 2*π) ∧ StrictPolygon (stripSeams r F) := by
  obtain ⟨_,hr,hv⟩ := verified_ge6 hk
  exact high_of_atlas hr hv h hs

end HeunSpectralTrees.Finite.High
