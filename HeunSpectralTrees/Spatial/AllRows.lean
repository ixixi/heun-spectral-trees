module

public import HeunSpectralTrees.Spatial.AllFinite
public import HeunSpectralTrees.Spatial.Uniform

@[expose] public section

/-! # The cutoff estimates for every row and every order -/

namespace HeunSpectralTrees.Spatial

open HeunSpectralTrees.Finite.High

theorem cutoff_table {k : ℕ} (r : Fin 6) (hr : (constants r).HasOrder k)
    {A : ℝ} (hA : A ≤ angularUpper k) (hA' : A ≤ 2) :
    CutBound k ((constants r).d/(2000:ℝ)) A (rowPrice r) := by
  rcases lt_or_ge k 32 with hk|hk
  · have hd := (Coefficients.constants_bounds r).1
    exact (finite_row r hr hk).mono (by linarith) hA
  · have h : r = 5 := by
      obtain ⟨r,hr'⟩ := r
      interval_cases r <;> simp [Coefficients.HasOrder,constants] at hr ⊢ <;> omega
    subst r
    rw [show (↑(constants 5).d : ℝ)/2000 = 7/8 by norm_num [constants]]
    exact (uniform_cutoffs hk).mono (by norm_num) hA'

end HeunSpectralTrees.Spatial
