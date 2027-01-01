module

public import HeunSpectralTrees.Finite.HighSchwarzMajorant

@[expose] public section

/-! # Holomorphicity of the normalized primitive on the open half-strip -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

variable {k : ℕ} {r u v : ℝ}

theorem U_line (k : ℕ) (r x y : ℝ) : U k r (x+y*I) =
    ∫ t in Iic x, Low.lineAt (D k r) y t := by simp [U,Low.lineAt]

theorem U_horizontal (hk : 1 < k) (hr : 0 < r) (x t y : ℝ) :
    U k r (t+y*I) - U k r (x+y*I) = ∫ s in x..t, Low.lineAt (D k r) y s := by
  rw [U_line,U_line]
  exact intervalIntegral.integral_Iic_sub_Iic (D_integrable hk hr y x) (D_integrable hk hr y t)

theorem U_vertical (hk : 1 < k) (hr : 0 < r) (hu : u ∈ Ioo 0 (π/k))
    (hv : v ∈ Ioo 0 (π/k)) (x : ℝ) :
    U k r (x+v*I) - U k r (x+u*I) = I * ∫ y in u..v, D k r (x+y*I) := by
  have hk₀ : 0 < k := by omega
  have h (R : ℝ) : (∫ t in R..x, Low.lineAt (D k r) u t) -
      (∫ t in R..x, Low.lineAt (D k r) v t) +
      I*(∫ y in u..v, D k r (x+y*I)) - I*(∫ y in u..v, D k r (R+y*I)) = 0 := by
    exact integral_boundary_rect_eq_zero_of_differentiableOn (D k r) (⟨R,u⟩:ℂ) (⟨x,v⟩:ℂ)
      (fun z hz => (D_regular hk₀ (z := z) (Low.between_interior hu hv hz.2)).differentiableWithinAt)
  have h₁ := intervalIntegral_tendsto_integral_Iic x (D_integrable hk hr u x) tendsto_id
  have h₂ := intervalIntegral_tendsto_integral_Iic x (D_integrable hk hr v x) tendsto_id
  have h₃ := ((D_bot hk₀ hr).vertical (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv)).const_mul I
  have h₄ := tendsto_nhds_unique (((h₁.sub h₂).add_const
    (I*∫ y in u..v, D k r (x+y*I))).sub h₃) ((tendsto_const_nhds (x := (0:ℂ))).congr'
      (Eventually.of_forall fun R => (h R).symm))
  rw [U_line,U_line]
  rw [mul_zero,sub_zero,← eq_neg_iff_add_eq_zero] at h₄
  rw [← neg_sub, h₄,neg_neg]

theorem U_sub (hk : 1 < k) (hr : 0 < r) {z w : ℂ} (hz : z ∈ slit k) (hw : w ∈ slit k) :
    U k r w - U k r z = wedgeIntegral z w (D k r) := by
  rw [wedgeIntegral,smul_eq_mul,← U_vertical hk hr hz hw w.re]
  change _ = (∫ t in z.re..w.re, Low.lineAt (D k r) z.im t) + _
  rw [← U_horizontal hk hr,re_add_im,re_add_im]
  ring

theorem U_deriv (hk : 1 < k) (hr : 0 < r) {z : ℂ} (hz : z ∈ slit k) :
    HasDerivAt (U k r) (D k r z) z := by
  have hu := (open_slit k).mem_nhds hz
  obtain ⟨b,hb,hs⟩ := Metric.mem_nhds_iff.mp hu
  have hd : DifferentiableOn ℂ (D k r) (Metric.ball z b) := fun w hw =>
    (D_regular (by omega) (hs hw)).differentiableWithinAt
  have h := hd.isConservativeOn.hasDerivAt_wedgeIntegral hd.continuousOn (Metric.mem_ball_self hb)
  apply (h.add_const (U k r z)).congr_of_eventuallyEq
  filter_upwards [hu] with w hw
  exact sub_eq_iff_eq_add.mp (U_sub hk hr hz hw)

end
end HeunSpectralTrees.Finite.High.Strip
