module

public import HeunSpectralTrees.Selection.ChartEndPrimitive
public import HeunSpectralTrees.Selection.ChartExtension
public import HeunSpectralTrees.Geometry.Primitive

/-!
# The normalized potential equals the geometric height high in the end
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Set Polynomial Bornology
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {μ : ProbabilityMeasure ℂ} {r : ℝ}

theorem auxiliary_end_height (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    ∀ᶠ z in cobounded ℂ, auxiliaryPotential μ z = endHeight k Q t z := by
  obtain ⟨R,hR⟩ := hs.exists_bound_of_continuousOn continuous_id.continuousOn
  let r := (max R 1)⁻¹
  have hr : 0 < r := inv_pos.mpr (lt_max_of_lt_right zero_lt_one)
  have hμ : (μ : Measure ℂ) (closedBall 0 r⁻¹)ᶜ = 0 := by
    change ∀ᵐ x ∂(μ : Measure ℂ), x ∈ closedBall 0 r⁻¹
    filter_upwards [(μ : Measure ℂ).support_mem_ae] with x hx
    rw [mem_closedBall,dist_zero_right,show r⁻¹ = max R 1 from inv_inv _]
    exact (hR x hx).trans (le_max_left _ _)
  have hfield := auxiliary_end_field hk hd hQ hs he
  rw [atTop_basis_Ioi.cobounded_of_norm.eventually_iff] at hfield
  obtain ⟨A,_,hA⟩ := hfield
  obtain ⟨_,B,_,_,hB⟩ := endHeight_bound hd hQ t
  let C := max (max A B) (max R 1)
  have hC : 0 < C := lt_max_of_lt_right (lt_max_of_lt_right zero_lt_one)
  have hreg (w : ℂ) (hw : C < ‖w‖) :
      w ∉ (μ : Measure ℂ).support ∧ ‖w⁻¹‖ < r ∧
      HasDerivAt (fun x ↦ -diskPrimitive μ x) (dslope (endFactor k Q t) 0 w⁻¹) w⁻¹ := by
    obtain ⟨hwa,hwb⟩ := max_lt_iff.mp hw
    have hw' : w ∉ (μ : Measure ℂ).support :=
      fun hw'' ↦ (max_lt_iff.mp hwb).1.not_ge (hR w hw'')
    have hw₀ : w ≠ 0 := norm_pos_iff.mp (hC.trans hw)
    have hr' : ‖w⁻¹‖ < r := by
      rw [norm_inv]; exact inv_lt_inv₀ (hC.trans hw) (lt_max_of_lt_right zero_lt_one) |>.mpr hwb
    exact ⟨hw',hr',auxiliary_primitive_deriv hQ hs hw' hμ hr' hw₀ (hA (show w ∈ norm ⁻¹' Ioi A from (max_lt_iff.mp hwa).1))⟩
  rw [atTop_basis_Ioi.cobounded_of_norm.eventually_iff]
  refine ⟨C,trivial,fun z hz ↦ ?_⟩
  change C < ‖z‖ at hz
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (hC.trans hz)
  let F := fun u : ℝ ↦ (diskPrimitive μ ((u:ℂ)*z)⁻¹).re
  have hdiff (u : ℝ) (hu : u ∈ Ici (1:ℝ)) :
      HasDerivAt F (heightCorrection k Q t z u) u := by
    have hu' : 0 < u := zero_lt_one.trans_le hu
    have hw : C < ‖(u:ℂ)*z‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu']
      exact hz.trans_le (le_mul_of_one_le_left (norm_nonneg _) hu)
    simpa only [neg_neg,F] using correction_deriv hQ hz₀ hu' (hreg _ hw).2.2
  have hi : IntegrableOn (heightCorrection k Q t z) (Ioi 1) := by
    refine (hB z (max_lt_iff.mp (max_lt_iff.mp hz).1).2).1.congr_fun ?_ measurableSet_Ioi
    intro u hu
    have hu' : 0 < u := zero_lt_one.trans hu
    exact congrArg (fun x : ℂ ↦ (x.re - 1) / u)
      (endFactor_inv hd t (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu'.ne') hz₀))
  have ht : Tendsto (fun x : ℝ ↦ ((x:ℂ)*z)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero,zero_mul,mul_inv] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero).mul_const z⁻¹
  have hf : Tendsto F atTop (𝓝 0) := by
    have hc := (analytic_diskPrimitive hμ _ (mem_ball_self hr)).continuousAt.tendsto.comp ht
    rw [show diskPrimitive μ 0 = 0 by simp [diskPrimitive]] at hc
    exact Complex.continuous_re.continuousAt.tendsto.comp hc
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hdiff hi hf
  rw [auxiliaryPotential_off_support hs (hreg z hz).1,endHeight_formula hd t hz₀,hint]
  simp only [F,Complex.ofReal_one,one_mul,diskPrimitive_eq_logKernel hμ
    (hreg z hz).2.1 (inv_ne_zero hz₀),inv_inv,norm_inv,Real.log_inv]
  ring

end HeunSpectralTrees.Selection
