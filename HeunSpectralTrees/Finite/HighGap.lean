module

public import HeunSpectralTrees.Finite.HighTable
public import HeunSpectralTrees.Finite.HighFinal

@[expose] public section

/-! # Applying the six scalar comparisons to an arbitrary order -/

namespace HeunSpectralTrees.Finite.High

noncomputable section

theorem first_ge_five (r : Fin 6) : 5 ≤ (constants r).first := by
  obtain ⟨r,hr⟩ := r
  interval_cases r <;> norm_num [constants]

theorem P_first {r : Fin 6} {k : ℕ} (h : (constants r).HasOrder k) :
    1 ≤ P k ∧ P k ≤ P (constants r).first ∧ P (constants r).first ≤ 6/5 := by
  have hm : (0:ℝ) < (constants r).first := by exact_mod_cast h.1
  have hmk : ((constants r).first:ℝ) ≤ k := by exact_mod_cast h.2.1
  have hk := hm.trans_le hmk
  refine ⟨?_,?_,(range_order (first_ge_five r)).2.2.1⟩
  · rw [P,le_div_iff₀ hk]
    linarith
  · unfold P
    rw [div_le_div_iff₀ hk hm]
    linarith

theorem increasing_poly (r : Fin 6) {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) (hy : y ≤ 6/5) :
    let c := constants r
    c.f₁ x+c.f₂ x ≤ c.f₁ y+c.f₂ y := by
  let c := constants r
  have hs : 0 ≤ ((c.b:ℝ)/1000+(c.f:ℝ)/1000) +
      ((c.c:ℝ)/1000+(c.g:ℝ)/1000)*(x+y) := by
    unfold c
    obtain ⟨r,hr⟩ := r
    interval_cases r <;> norm_num [constants] <;> linarith
  change c.f₁ x+c.f₂ x ≤ c.f₁ y+c.f₂ y
  unfold Coefficients.f₁ Coefficients.f₂ quadratic
  linarith only [mul_nonneg (sub_nonneg.mpr h) hs]

theorem final_le_upper {r : Fin 6} {k : ℕ} (h : (constants r).HasOrder k)
    {spatial : ℝ} (hs : spatial ≤ Spatial.rowPrice r) :
    finalBound k (constants r) spatial ≤ errorUpper r := by
  obtain ⟨h₁,h₂,h₃⟩ := P_first h
  have hlo := expPartials_exact.1.symm.le.trans lambda_bounds.2.1
  have hhi := lambda_bounds.2.2.trans expPartials_exact.2.le
  have hB : 0 ≤ B := by unfold B; norm_num
  have hlow := mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℝ) ≤ 88/100)) (1/2)) hB
  have hcoef : 4/27*a₀ ≤ 4/27*(B*C^2*lambdaHi) := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hhi (mul_nonneg hB (sq_nonneg _))) (by norm_num)
  have hmul := mul_le_mul hcoef h₂ (le_trans zero_le_one h₁)
    (by unfold lambdaHi B; positivity)
  exact add_le_add (add_le_add (add_le_add
    (add_le_add (increasing_poly r h₁ h₂ h₃) le_rfl) hlow) hmul) hs

theorem scalar_gap {r : Fin 6} {k : ℕ} (h : (constants r).HasOrder k)
    {spatial : ℝ} (hs : spatial ≤ Spatial.rowPrice r) :
    finalBound k (constants r) spatial < target k - 2/100 := by
  obtain ⟨_,_,_,hgap,hbig⟩ := table_entries r
  linarith only [final_le_upper h hs,hbig,hgap.1,target_lower (first_ge_five r) h.2.1]

theorem gap_of_reduction {k : ℕ} {s : ℝ → Profile k} (h : Dynamics s) (e : Ends s)
    {r : Fin 6} (hr : (constants r).HasOrder k) (hv : Verified r (constants r).initial)
    {Z₂ spatial err : ℝ} (hs : spatial ≤ Spatial.rowPrice r)
    (hlog : Z₂ ≤ (1-Real.exp (-2*(C^2*∫ t, logDensity s t)))/2)
    (hred : err ≤ B*Z₂+((constants r).d:ℝ)/1000+spatial+∫ t, costDensity s r hr t) :
    err < target k - 2/100 :=
  (final_of_reduction h e hr hv hlog hred).trans_lt (scalar_gap hr hs)

end
end HeunSpectralTrees.Finite.High
