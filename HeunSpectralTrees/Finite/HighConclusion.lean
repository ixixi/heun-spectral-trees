module

public import HeunSpectralTrees.Finite.HighReference
public import HeunSpectralTrees.Finite.Polygon
public import HeunSpectralTrees.Finite.HighGap

@[expose] public section

/-! # Orientation and triple signs from the adjacent weighted errors -/

namespace HeunSpectralTrees.Finite.High

open scoped ComplexConjugate Real

noncomputable section

variable {k : ℕ}

def error (hk : 5 ≤ k) (z w : ℂ) (p q : ℝ) :=
  ‖weighted p q (z-(nominal hk).plus) (w-(nominal hk).minus)‖

theorem close_of_reduction (hk : 5 ≤ k) {z w : ℂ}
    {s : ℝ → Profile k} (h : Dynamics s) (e : Ends s)
    {r : Fin 6} (hr : (constants r).HasOrder k) (hv : Verified r (constants r).initial)
    {Z₂ : ℝ} (hlog : Z₂ ≤ (1-Real.exp (-2*(C^2*∫ t, logDensity s t)))/2)
    (hred : ∀ p q : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      error hk z w p q ≤ B*Z₂+((constants r).d:ℝ)/1000+Spatial.rowPrice r+
        ∫ t, costDensity s r hr t) : (nominal hk).Close z w := by
  intro p q hp hp' hq hq'
  rw [goal_eq]
  exact gap_of_reduction h e hr hv le_rfl hlog (hred p q hp hp' hq hq')

theorem high_of_close (hk : 5 ≤ k) {S I f : Fin (k+1) → ℂ}
    (hs : ∀ j, S (j+1)-S j = -2*Complex.I*(↑(Real.sin (π/k)) : ℂ)*I j)
    (hf : ∀ i, f i ≠ 0) (step : ∀ i, f (i+1) = f i*frameStep k)
    {d : Fin (k+1) → ℝ} (hd : ∀ j, 0 < d j)
    (h : ∀ j, (nominal hk).Close (f j*((d (j+1) : ℂ)*I (j+1))) (f j*((d j : ℂ)*I j))) :
    Clockwise I ∧ (∀ j, 1/100/((k:ℝ)+1) < turns I j) ∧
      (∑ i, turns I i = 2*π) ∧ StrictPolygon S := by
  have hturn (j : Fin (k+1)) := axis_turn (hf j) (hd (j+1)) (hd j) (h j)
  have ho : Clockwise I := fun j => (hturn j).1
  have ht := total_actual hk hf step (U := fun j => ((d j:ℂ)*I j)) h
  have htotal : ∑ i, turns I i = 2*π := by
    have he (i : Fin (k+1)) : turns (fun j => (d j:ℂ)*I j) i = turns I i := by
      simpa using turns_scale (V := I) (a := 1) one_ne_zero hd i
    simp_rw [he] at ht
    exact ht
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hp := Real.sin_pos_of_pos_of_lt_pi (show 0 < π/k by positivity)
    (div_lt_self Real.pi_pos hk')
  exact ⟨ho,fun j => (hturn j).2.1,htotal,seam_polygon
    (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hp.ne')) hs ho htotal⟩

end
end HeunSpectralTrees.Finite.High
