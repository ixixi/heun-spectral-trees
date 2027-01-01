module

public import HeunSpectralTrees.Finite.LowFlux
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! # Horizontal lines and their limits in a closed angular sector -/

namespace HeunSpectralTrees.Finite.Low

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate

noncomputable section

def lineAt (F : ℂ → ℂ) (y x : ℝ) := F (x+y*I)

def EndsAtZero (F : ℂ → ℂ) (a b : ℝ) (l : Filter ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in l, ∀ y ∈ Icc a b, ‖F (x+y*I)‖ ≤ ε

structure SectorData (F : ℂ → ℂ) (a b : ℝ) : Prop where
  lines : ∀ y ∈ Icc a b, Integrable (lineAt F y)
  majorant : ∃ M : ℝ → ℝ, Integrable M ∧ ∀ y ∈ Icc a b, ∀ᵐ x : ℝ, ‖lineAt F y x‖ ≤ M x
  trace : ∀ᵐ x : ℝ, ContinuousOn (fun y => lineAt F y x) (Icc a b)
  interior : ∀ z : ℂ, z.im ∈ Ioo a b → DifferentiableAt ℂ F z ∧ F z ≠ 0
  pos : EndsAtZero F a b atTop
  neg : EndsAtZero F a b atBot

variable {F : ℂ → ℂ} {a b : ℝ}

theorem SectorData.continuous_integral (d : SectorData F a b) (s : Set ℝ) :
    ContinuousOn (fun y => ∫ x in s, lineAt F y x) (Icc a b) := by
  obtain ⟨M,hM,hm⟩ := d.majorant
  intro y hy
  refine tendsto_integral_filter_of_dominated_convergence M ?_ ?_ hM.integrableOn ?_
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact (d.lines t ht).aestronglyMeasurable.restrict
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact ae_restrict_of_ae (hm t ht)
  filter_upwards [ae_restrict_of_ae d.trace] with x hx
  exact hx y hy

theorem SectorData.continuous_tip (d : SectorData F a b) :
    ContinuousOn (fun y => tipValue (lineAt F y)) (Icc a b) := by
  simpa only [tipValue,Measure.restrict_univ] using! (d.continuous_integral univ).neg

theorem SectorData.bounded_primitive (d : SectorData F a b)
    {M : ℝ → ℝ} (hM : Integrable M)
    (hm : ∀ y ∈ Icc a b, ∀ᵐ x : ℝ, ‖lineAt F y x‖ ≤ M x)
    {y : ℝ} (hy : y ∈ Icc a b) (x : ℝ) :
    ‖shorePrimitive (lineAt F y) x‖ ≤ ∫ t, M t :=
  (primitive_norm (d.lines y hy) x).trans (integral_mono_ae (d.lines y hy).norm hM (hm y hy))

theorem SectorData.continuous_flux (d : SectorData F a b) :
    ContinuousOn (fun y => shoreFlux (lineAt F y)) (Icc a b) := by
  obtain ⟨M,hM,hm⟩ := d.majorant
  intro y hy
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => (∫ x, M x)*M t) ?_ ?_ (hM.const_mul _) ?_
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact (flux_integrable (d.lines t ht)).aestronglyMeasurable
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    filter_upwards [hm t ht] with x hx
    rw [norm_mul,norm_conj]
    have hh := d.bounded_primitive hM hm ht x
    exact mul_le_mul hh hx (norm_nonneg _) ((norm_nonneg _).trans hh)
  filter_upwards [d.trace] with x hx
  exact (continuous_conj.continuousAt.comp_continuousWithinAt
    ((d.continuous_integral (Ioi x)).neg y hy)).mul (hx y hy)

theorem EndsAtZero.vertical {l : Filter ℝ} (d : EndsAtZero F a b l)
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    Tendsto (fun x : ℝ => ∫ y in u..v, F (x+y*I)) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp := abs_nonneg (v-u)
  have hd : 0 < |v-u|+1 := by positivity
  filter_upwards [d (ε/(|v-u|+1)) (by positivity)] with x hx
  rw [Real.dist_eq,sub_zero,abs_norm]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun y (hy : y ∈ uIoc u v) => hx y
      ((uIcc_subset_Icc hu hv) (uIoc_subset_uIcc hy)))
  apply hh.trans_lt
  rw [div_mul_eq_mul_div,div_lt_iff₀ hd]
  linarith

end
end HeunSpectralTrees.Finite.Low
