module

public import HeunSpectralTrees.Finite.Row2
public import HeunSpectralTrees.Finite.HighByFields

@[expose] public section

/-! # The complete four-variable check in orders eight through ten -/

namespace HeunSpectralTrees.Finite.High

open scoped Real

variable {k : ℕ}

theorem order_8_10 (hk : 8 ≤ k) (hk' : k ≤ 10) : (constants 2).HasOrder k := by
  simp [Coefficients.HasOrder,constants,hk,hk']

theorem box_8_10 {p z D v : ℝ} (hk : 8 ≤ k) (hk' : k ≤ 10)
    (h : Domain k p z D v) :
    (Datum.mk k p z D v 2 h (order_8_10 hk hk')).Estimate :=
  Verified.initial Generated.row2_root

theorem high_8_10_of_fourier {x : Sectors k} (hk : 8 ≤ k) (hk' : k ≤ 10)
    {S I f : Fin (k+1) → ℂ}
    (hs : ∀ j, S (j+1)-S j = -2*Complex.I*(↑(Real.sin (π/k)) : ℂ)*I j)
    (hf : ∀ i, f i ≠ 0) (step : ∀ i, f (i+1) = f i*frameStep k)
    {d : Fin (k+1) → ℝ} (hd : ∀ j, 0 < d j) (h : Aligned x I f d) :
    Clockwise I ∧ (∀ j, 1/100/((k:ℝ)+1) < turns I j) ∧
      (∑ i, turns I i = 2*π) ∧ StrictPolygon S :=
  high_of_fourier (order_8_10 hk hk') Generated.row2_root hs hf step hd h

end HeunSpectralTrees.Finite.High
