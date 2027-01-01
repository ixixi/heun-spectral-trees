module

public import HeunSpectralTrees.Finite.Row5

@[expose] public section

/-! # The unrestricted last row of the four-variable estimate -/

namespace HeunSpectralTrees.Finite.High

theorem last_order {k : ℕ} (hk : 32 ≤ k) : (constants 5).HasOrder k := by
  simp [Coefficients.HasOrder,constants,hk]

theorem box_ge32 {k : ℕ} {p z D v : ℝ} (hk : 32 ≤ k)
    (h : Domain k p z D v) :
    (Datum.mk k p z D v 5 h (last_order hk)).Estimate :=
  Verified.initial Generated.row5_root

end HeunSpectralTrees.Finite.High
