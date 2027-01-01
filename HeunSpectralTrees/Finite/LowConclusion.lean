module

public import HeunSpectralTrees.Finite.Polygon
public import HeunSpectralTrees.Finite.LowFinite

@[expose] public section

/-! # Passage to the polygon and the two-ray boundary cases -/

namespace HeunSpectralTrees.Finite.Low

open scoped ComplexConjugate Real

variable {k : ℕ}

theorem boundary_orientation (hk : k = 3 ∨ k = 4)
    {o : Order} (ho : o.Legal k) {op : Move} (hop : op.Legal k)
    {w : ℕ → ℝ} (hw : ∀ j < k, 0 < w j)
    {a : ℂ} (ha : a ≠ 0) :
    Clockwise (fun j : Fin (k+1) => a*exchange k (rayPeriods k o w) op j.val) := by
  intro j
  rw [factor_orientation ha,cyclic_next (by omega)]
  exact low_finite hk ho hop j.isLt w hw

theorem low_of_deformation (hk : k = 3 ∨ k = 4) {S : Fin (k+1) → ℂ}
    {V : ℝ → Fin (k+1) → ℂ}
    (hc : ∀ i, ContinuousOn (fun t => V t i) (Set.Icc 0 1))
    (ho : ∀ t ∈ Set.Icc 0 1, Clockwise (V t))
    (hreg : ∀ i, turns (V 0) i = 2*π/((k:ℝ)+1))
    (hs : ∀ i, S (i+1)-S i = -2*Complex.I*(↑(Real.sin (π/k)) : ℂ)*V 1 i) :
    Clockwise (V 1) ∧ (∑ i, turns (V 1) i = 2*π) ∧ StrictPolygon S := by
  have ht := (total_turn hc ho).trans (regular_sum hreg)
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hp := Real.sin_pos_of_pos_of_lt_pi (show 0 < π/k by positivity)
    (div_lt_self Real.pi_pos hk')
  have he := ho 1 (Set.right_mem_Icc.mpr zero_le_one)
  exact ⟨he,ht,seam_polygon (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hp.ne')) hs he ht⟩

end HeunSpectralTrees.Finite.Low
