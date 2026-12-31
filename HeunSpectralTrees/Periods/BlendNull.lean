module

public import HeunSpectralTrees.Periods.Blend
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Ring

/-! # Null sets under beta splitting and nonconstant real projections -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real

variable {μ : Measure ℂ} {a b : ℝ} {ξ : ℂ}

theorem beta_absolute (a b : ℝ) : betaMeasure a b ≪ volume :=
  withDensity_absolutelyContinuous _ _

theorem blend_ae_iff (ha : 0 < a) (hb : 0 < b) [IsFiniteMeasure μ]
    {P : ℂ → Prop} (hp : MeasurableSet {z | P z}) :
    (∀ᵐ z ∂betaBlend a b ξ μ, P z) ↔
    ∀ᵐ x ∂betaMeasure a b, ∀ᵐ y ∂μ, P (blend ξ (x,y)) := by
  have := isProbabilityMeasureBeta ha hb
  rw [betaBlend, ae_map_iff (blend_continuous ξ).measurable.aemeasurable hp]
  exact Measure.ae_prod_iff_ae_ae ((blend_continuous ξ).measurable hp)

theorem blend_ae_rev (ha : 0 < a) (hb : 0 < b) [IsFiniteMeasure μ]
    {P : ℂ → Prop} (hp : MeasurableSet {z | P z}) :
    (∀ᵐ z ∂betaBlend a b ξ μ, P z) ↔
    ∀ᵐ y ∂μ, ∀ᵐ x ∂betaMeasure a b, P (blend ξ (x,y)) := by
  have := isProbabilityMeasureBeta ha hb
  rw [blend_ae_iff ha hb hp]
  exact Measure.ae_ae_comm (p := fun x y => P (blend ξ (x,y)))
    ((blend_continuous ξ).measurable hp)

theorem blend_absolute (ha : 0 < a) (hb : 0 < b) [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) (ξ : ℂ) : betaBlend a b ξ μ ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs h
  rw [measure_eq_zero_iff_ae_notMem]
  apply (blend_ae_iff ha hb (P := fun z => z ∉ s) hs.compl).mpr
  have h₁ : ∀ᵐ x ∂betaMeasure a b, x ≠ 1 :=
    (beta_absolute a b).ae_le (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (1:ℝ)))
  filter_upwards [h₁] with x hx
  apply hμ.ae_le
  change ∀ᵐ y : ℂ ∂volume, blend ξ (x,y) ∉ s
  have hh := (quasiMeasurePreserving_add_left (volume : Measure ℂ) ((x:ℂ)*ξ)).comp
    (Measure.quasiMeasurePreserving_smul volume (sub_ne_zero.mpr hx.symm))
  simpa only [blend,Function.comp_apply,Complex.real_smul,Complex.ofReal_sub,
    Complex.ofReal_one] using hh.ae (measure_eq_zero_iff_ae_notMem.mp h : ∀ᵐ z ∂volume, z ∉ s)

theorem beta_affine_null (a b p q : ℝ) (hn : p ≠ q) {s : Set ℝ} (hs : volume s = 0) :
    ∀ᵐ x ∂betaMeasure a b, x*p + (1-x)*q ∉ s := by
  apply (beta_absolute a b).ae_le
  have hh := (quasiMeasurePreserving_add_right (volume : Measure ℝ) q).comp
    (Measure.quasiMeasurePreserving_smul volume (sub_ne_zero.mpr hn))
  filter_upwards [hh.ae (measure_eq_zero_iff_ae_notMem.mp hs : ∀ᵐ z ∂volume, z ∉ s)] with x hx
  rwa [show x*p + (1-x)*q = (p-q)*x+q by ring]

theorem blend_real_linear (L : ℂ →L[ℝ] ℝ) (ξ z : ℂ) (x : ℝ) :
    L (blend ξ (x,z)) = x*L ξ + (1-x)*L z := by
  have h : blend ξ (x,z) = x • ξ + (1-x) • z := by
    simp only [blend,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
  rw [h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem blend_level_zero (ha : 0 < a) (hb : 0 < b) [IsFiniteMeasure μ]
    (L : ℂ →L[ℝ] ℝ) (c : ℝ) (h : L ξ ≠ c ∨ ∀ᵐ y ∂μ, L y ≠ c) :
    ∀ᵐ z ∂betaBlend a b ξ μ, L z ≠ c := by
  apply (blend_ae_rev ha hb (measurableSet_eq_fun L.continuous.measurable measurable_const).compl).mpr
  have hh : ∀ᵐ y ∂μ, L ξ ≠ c ∨ L y ≠ c := h.elim
    (fun e => Eventually.of_forall fun _ => .inl e) (fun e => e.mono fun _ h' => .inr h')
  filter_upwards [hh] with y hy
  by_cases hn : L ξ = L y
  · have hn' : L y ≠ c := by rwa [hn, or_self] at hy
    refine Eventually.of_forall fun x => ?_
    rw [blend_real_linear,hn,show x*L y+(1-x)*L y = L y by ring]
    exact hn'
  · simp_rw [blend_real_linear]
    simpa only [mem_singleton_iff] using beta_affine_null a b _ _ hn (measure_singleton c)

end HeunSpectralTrees.Periods
