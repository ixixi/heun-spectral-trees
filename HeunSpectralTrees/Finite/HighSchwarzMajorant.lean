module

public import HeunSpectralTrees.Finite.HighSchwarzBound

@[expose] public section

/-! # Horizontal integrability on every left half-strip -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

variable {k : ℕ} {r : ℝ}

theorem D_local (hk : 0 < k) (hr : 0 < r) {z : ℂ} (hx : -1 ≤ z.re) (he : z.re ≠ 0) :
    ‖D k r z‖ ≤ (r*Real.exp z.re)*(Real.exp (-(k:ℝ))^(-(k:ℝ)⁻¹)*|z.re|^(-(k:ℝ)⁻¹)) := by
  rw [D_norm hk hr he,← Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (mul_pos (Real.exp_pos _) (abs_pos.mpr he))
    (core_local hk hx) (by simp)

theorem D_bound (hk : 1 < k) (hr : 0 < r) (b : ℝ) :
    ∃ M : ℝ → ℝ, Integrable M ∧ ∀ y : ℝ, ∀ᵐ x ∂volume.restrict (Iic b),
      ‖Low.lineAt (D k r) y x‖ ≤ M x := by
  have h : 0 < k := by omega
  have hp : -1 < -(k:ℝ)⁻¹ := neg_lt_neg (inv_lt_one_of_one_lt₀ (by exact_mod_cast hk))
  have hl := (integrableOn_exp_Iic (-1)).const_mul (r*(1/2:ℝ)^(-(k:ℝ)⁻¹))
  have hu : LocallyIntegrable (fun t : ℝ => |t| ^ (-(k:ℝ)⁻¹)) volume := by
    intro x
    simpa using (Low.singular_factor (x := x) (y := 0) (g := fun _ => 1) hp
      (Eventually.of_forall fun _ => continuousAt_const))
  have hc : Continuous (fun x : ℝ => r*Real.exp x) := by fun_prop
  have hh := (IntegrableOn.continuousOn_mul hc.continuousOn
    ((hu.integrableOn_isCompact (isCompact_Icc (a := -1) (b := b))).const_mul
      (Real.exp (-(k:ℝ))^(-(k:ℝ)⁻¹))) isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine ⟨_,((integrable_indicator_iff measurableSet_Iic).mpr hl).add
    ((integrable_indicator_iff measurableSet_Ioc).mpr hh),?_⟩
  intro y
  filter_upwards [ae_restrict_mem measurableSet_Iic,
    ae_restrict_of_ae (show ∀ᵐ x : ℝ, x ≠ 0 from ae_iff.mpr (by simp))] with x hx he
  change x ≤ b at hx
  by_cases ha : x ≤ -1
  · simpa [indicator,ha,hx,not_lt.mpr ha,Low.lineAt] using
      D_tail (z := (x:ℂ)+y*I) h hr (by simpa)
  simpa [indicator,ha,hx,lt_of_not_ge ha,Low.lineAt] using
    D_local (z := (x:ℂ)+y*I) h hr (by simpa using (lt_of_not_ge ha).le) (by simpa)

theorem D_measurable (k : ℕ) (r y : ℝ) : Measurable (Low.lineAt (D k r) y) := by
  unfold Low.lineAt D core
  fun_prop

theorem D_integrable (hk : 1 < k) (hr : 0 < r) (y b : ℝ) :
    IntegrableOn (Low.lineAt (D k r) y) (Iic b) := by
  obtain ⟨M,hM,hm⟩ := D_bound hk hr b
  exact hM.integrableOn.mono' (D_measurable _ _ _).aestronglyMeasurable (hm y)

end
end HeunSpectralTrees.Finite.High.Strip
