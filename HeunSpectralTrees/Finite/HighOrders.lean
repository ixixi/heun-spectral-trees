module

public import HeunSpectralTrees.Finite.Row0
public import HeunSpectralTrees.Finite.HighOrdersSix

@[expose] public section

/-! # The four-variable inequality in all orders at least five -/

namespace HeunSpectralTrees.Finite.High

open scoped Real

variable {k : ℕ}

theorem Verified.all_rows (r : Fin 6) : Verified r (constants r).initial := by
  obtain ⟨i,hi⟩ := r
  interval_cases i
  · exact Generated.row0_root
  · exact Generated.row1_root
  · exact Generated.row2_root
  · exact Generated.row3_root
  · exact Generated.row4_root
  · exact Generated.row5_root

theorem box_all {p z D v : ℝ} {r : Fin 6} (h : Domain k p z D v)
    (hr : (constants r).HasOrder k) :
    (Datum.mk k p z D v r h hr).Estimate :=
  Verified.initial (Verified.all_rows r)

theorem verified_ge5 (hk : 5 ≤ k) :
    ∃ r : Fin 6, (constants r).HasOrder k ∧ Verified r (constants r).initial := by
  obtain ⟨r,hr⟩ := Coefficients.cover_orders hk
  exact ⟨r,hr,Verified.all_rows r⟩

theorem high_ge5_of_atlas (hk : 5 ≤ k)
    {r : Radii k} {F : Fin (k+1) → ℂ → ℂ} {a : ℂ} {I : Fin (k+1) → ℂ}
    (h : Atlas r F a)
    (hs : ∀ j, stripSeams r F (j+1)-stripSeams r F j =
      -2*Complex.I*(↑(Real.sin (π/k)) : ℂ)*I j) :
    Clockwise I ∧ (∀ j, 1/100/((k:ℝ)+1) < turns I j) ∧
      (∑ i, turns I i = 2*π) ∧ StrictPolygon (stripSeams r F) := by
  obtain ⟨_,hr,hv⟩ := verified_ge5 hk
  exact high_of_atlas hr hv h hs

end HeunSpectralTrees.Finite.High
