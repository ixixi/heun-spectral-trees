module

public import HeunSpectralTrees.Finite.LowThree
public import HeunSpectralTrees.Finite.LowFour
public import HeunSpectralTrees.Finite.LowContour

@[expose] public section

/-! The finite two-ray assertion, including both exchanges in order four. -/

namespace HeunSpectralTrees.Finite.Low

open scoped ComplexConjugate

theorem audit_pass {k : ℕ} (hk : k = 3 ∨ k = 4) : (audit k (orders k)).strict = true := by
  rcases hk with rfl|rfl
  · rw [table_three]
  · rw [table_four]

theorem low_finite {k : ℕ} (hk : k = 3 ∨ k = 4)
    {o : Order} (ho : o.Legal k) {op : Move} (hop : op.Legal k)
    {i : ℕ} (hi : i < k+1) (w : ℕ → ℝ) (hw : ∀ j < k, 0 < w j) :
    let v := exchange k (rayPeriods k o w) op
    (conj (v i) * v (adjacent k i)).im < 0 := by
  obtain ⟨hn,hp⟩ := all_coefficients (audit_pass hk) ho hop hi
  have hs := strict_of_coefficients hk _ _ hn hp w hw
  rw [exchange_eval (by omega), exchange_eval (by omega)] at hs
  simp only [radial_eval hk ho] at hs
  exact hs

end HeunSpectralTrees.Finite.Low
