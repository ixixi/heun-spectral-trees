module

public import HeunSpectralTrees.Spatial.PolyIntegral

@[expose] public section

/-! # Uniform errors after integration -/

namespace HeunSpectralTrees.Spatial

open Real Set MeasureTheory

noncomputable section

theorem monomial_integral (m : ℕ) :
    (∫ t in (0:ℝ)..1, t^m) = 1/((m:ℝ)+1) := by
  rw [integral_pow]
  simp

theorem weight_int (m : ℕ) (c : ℝ) :
    (∫ t in (0:ℝ)..1, 2*(1-t)*t^m*c) =
    2*c*(1/((m:ℝ)+1)-1/((m:ℝ)+2)) := by
  have he (t : ℝ) : 2*(1-t)*t^m*c = 2*c*(t^m-t^(m+1)) := by rw [pow_succ]; ring
  have hc (n : ℕ) : Continuous (fun t : ℝ => t^n) := by fun_prop
  simp only [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    ((hc m).intervalIntegrable ..) ((hc (m+1)).intervalIntegrable ..),
    monomial_integral,monomial_integral,Nat.cast_succ]
  ring

theorem integrand_error {f g : ℝ → ℝ} {c : ℝ} (m : ℕ) (hf : Continuous f)
    (hg : Continuous g) (herr : ∀ u ∈ Icc (0:ℝ) 1, |f u - g u| ≤ c)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    |(∫ t in (0:ℝ)..1, -2*(1-t)*t^m*f (x*t)) -
      (∫ t in (0:ℝ)..1, -2*(1-t)*t^m*g (x*t))| ≤
      2*c*(1/((m:ℝ)+1)-1/((m:ℝ)+2)) := by
  have hc : Continuous (fun t : ℝ => 2*(1-t)*t^m*c) := by fun_prop
  have h₁ : Continuous (fun t : ℝ => -2*(1-t)*t^m*f (x*t)) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => -2*(1-t)*t^m*g (x*t)) := by fun_prop
  rw [← intervalIntegral.integral_sub (h₁.intervalIntegrable ..) (h₂.intervalIntegrable ..),
    ← Real.norm_eq_abs,← weight_int]
  apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ (hc.intervalIntegrable ..)
  refine ae_of_all _ fun t ht => ?_
  have ht₀ := ht.1.le
  have ht₁ := sub_nonneg.mpr ht.2
  have hu : x*t ∈ Icc 0 1 := ⟨mul_nonneg hx.1 ht₀,(mul_le_of_le_one_right hx.1 ht.2).trans hx.2⟩
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul,neg_mul,neg_mul,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ 2*(1-t)*t^m)]
  exact mul_le_mul_of_nonneg_left (herr _ hu) (by positivity)

theorem meanD_error {x : ℝ} (hx : x ∈ Icc 0 1) : |meanD x-poly1 x| ≤ 1/1000 := by
  have h₁ : Continuous turnD := by unfold turnD; fun_prop
  have h₂ : Continuous appD := by unfold appD cos12; fun_prop
  have h := integrand_error 1 h₁ h₂ (fun _ ht => (turn_errors ht).1) hx
  simp only [pow_one,poly1_int] at h
  unfold meanD
  norm_num at h ⊢
  exact h

theorem meanDD_error {x : ℝ} (hx : x ∈ Icc 0 1) : |meanDD x-poly2 x| ≤ 1/60 := by
  have h₁ : Continuous turnDD := by unfold turnDD; fun_prop
  have h₂ : Continuous appDD := by unfold appDD cos12 sin11; fun_prop
  have h := integrand_error 2 h₁ h₂ (fun _ ht => (turn_errors ht).2) hx
  rw [poly2_int] at h
  unfold meanDD
  norm_num at h ⊢
  exact h

end
end HeunSpectralTrees.Spatial
