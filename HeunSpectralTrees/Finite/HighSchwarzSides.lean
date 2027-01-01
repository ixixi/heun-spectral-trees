module

public import HeunSpectralTrees.Finite.HighSchwarzPrimitive

@[expose] public section

/-! # Image directions along the two parts of the upper boundary -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

variable {k : ℕ} {r x : ℝ}

def oblique (k : ℕ) (z : ℂ) := z.re*Real.sin (π/k)-z.im*Real.cos (π/k)

theorem bank_core (hk : 0 < k) {z : ℂ} (hx : z.re < 0) (hy : z.im = π/k ∨ z.im = -(π/k)) :
    (log (core k z)/k).im = 0 := by
  have hn : (k:ℝ) ≠ 0 := by positivity
  rw [← ofReal_natCast,div_ofReal_im,log_im]
  apply div_eq_zero_iff.mpr
  refine Or.inl (arg_eq_zero_iff.mpr ⟨(core_left hk hx).le,?_⟩)
  rw [core_im]
  rcases hy with h|h <;> simp [h,mul_div_cancel₀ _ hn]

theorem D_slant (hk : 0 < k) (r : ℝ) (hx : x < 0) :
    oblique k (D k r (x+(π/k:ℝ)*I)) = 0 := by
  have h := bank_core (z := x+(π/k:ℝ)*I) hk (by simpa) (Or.inl (by simp))
  simp only [oblique,D,mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,sub_zero,
    exp_re,exp_im,sub_im,h]
  simp
  ring

theorem D_horizontal (hk : 0 < k) (r : ℝ) (hx : 0 < x) :
    (D k r (x+(π/k:ℝ)*I)).im = 0 := by
  have he : (x:ℂ)+(π/k:ℝ)*I ∈ enclosed k := by
    simpa [enclosed] using (show (0:ℝ) ≤ π/k by positivity)
  have h := bank_core (z := -(x+(π/k:ℝ)*I)) hk (by simpa) (Or.inr (by simp))
  rw [D_right hk he (by simpa)]
  simp only [mul_im,exp_im,neg_im,h,neg_zero,Real.sin_zero,mul_zero,ofReal_im,zero_mul,add_zero]

theorem re_horizontal {f : ℝ → ℂ} {s : Set ℝ} (hi : IntegrableOn f s) :
    (∫ t in s, f t).re = ∫ t in s, (f t).re := (integral_re hi).symm

theorem im_horizontal {f : ℝ → ℂ} {s : Set ℝ} (hi : IntegrableOn f s) :
    (∫ t in s, f t).im = ∫ t in s, (f t).im := (integral_im hi).symm

theorem U_oblique (hk : 1 < k) (hr : 0 < r) (x y : ℝ) :
    oblique k (U k r (x+y*I)) = ∫ t in Iic x, oblique k (Low.lineAt (D k r) y t) := by
  have hi := D_integrable hk hr y x
  have hr' : IntegrableOn (fun t => (Low.lineAt (D k r) y t).re) (Iic x) := Integrable.re hi
  have hi' : IntegrableOn (fun t => (Low.lineAt (D k r) y t).im) (Iic x) := Integrable.im hi
  rw [U_line,oblique,re_horizontal hi,im_horizontal hi,← integral_mul_const,
    ← integral_mul_const,← integral_sub (Integrable.mul_const hr' _) (Integrable.mul_const hi' _)]
  try rfl

theorem U_slant (hk : 1 < k) (hr : 0 < r) (hx : x ≤ 0) :
    oblique k (U k r (x+(π/k:ℝ)*I)) = 0 := by
  rw [U_oblique hk hr]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic,
    ae_restrict_of_ae (show ∀ᵐ u : ℝ, u ≠ 0 from ae_iff.mpr (by simp))] with t ht he
  exact D_slant (by omega) r (lt_of_le_of_ne ((mem_Iic.mp ht).trans hx) he)

theorem U_horizontal_im (hk : 1 < k) (hr : 0 < r) (hx : 0 ≤ x) :
    (U k r (x+(π/k:ℝ)*I)).im = (U k r ((π/k:ℝ)*I)).im := by
  have h := U_horizontal hk hr 0 x (π/k)
  rw [intervalIntegral.integral_of_le hx,ofReal_zero,zero_add] at h
  have hi := (D_integrable hk hr (π/k) x).mono_set (Ioc_subset_Iic_self (a := 0))
  rw [← sub_eq_zero,← sub_im,h,im_horizontal hi]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact D_horizontal (by omega) r ht.1

end
end HeunSpectralTrees.Finite.High.Strip
