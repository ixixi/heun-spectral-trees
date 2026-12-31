module

public import HeunSpectralTrees.Periods.BetaLaw
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Support of one beta split of a complex random variable -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real ENNReal

variable {a b : ℝ} {μ : Measure ℂ}

theorem betaPDF_set (ha : 0 < a) (hb : 0 < b) :
    {x | betaPDF a b x ≠ 0} = Ioo (0 : ℝ) 1 := by
  ext x
  by_cases hx : 0 < x ∧ x < 1
  · exact iff_of_true (ENNReal.ofReal_pos.mpr (betaPDFReal_pos hx.1 hx.2 ha hb)).ne' hx
  · simp [betaPDF, betaPDFReal, hx]

theorem beta_support (ha : 0 < a) (hb : 0 < b) :
    (betaMeasure a b).support = Icc (0 : ℝ) 1 := by
  have h (s : Set ℝ) : betaMeasure a b s = 0 ↔ volume (Ioo (0 : ℝ) 1 ∩ s) = 0 := by
    rw [betaMeasure, withDensity_apply_eq_zero (betaPDF_measurable a b), betaPDF_set ha hb]
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed isClosed_Icc
    rw [mem_ae_iff, h]
    rw [show Ioo (0 : ℝ) 1 ∩ (Icc 0 1)ᶜ = ∅ from Ioo_subset_Icc_self.disjoint_compl_right.eq_bot,measure_empty]
  · rw [← closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    apply closure_minimal _ Measure.isClosed_support
    intro x hx
    rw [Measure.mem_support_iff_forall]
    intro s hs
    rw [pos_iff_ne_zero, ne_eq, h]
    exact (volume.measure_pos_of_mem_nhds (inter_mem (isOpen_Ioo.mem_nhds hx) hs)).ne'

def blend (ξ : ℂ) (p : ℝ × ℂ) := (p.1 : ℂ)*ξ + (1-p.1 : ℂ)*p.2

@[fun_prop] theorem blend_continuous (ξ : ℂ) : Continuous (blend ξ) := by
  unfold blend
  fun_prop

def betaBlend (a b : ℝ) (ξ : ℂ) (μ : Measure ℂ) :=
  ((betaMeasure a b).prod μ).map (blend ξ)

theorem blend_probability (ha : 0 < a) (hb : 0 < b) [IsProbabilityMeasure μ] (ξ : ℂ) :
    IsProbabilityMeasure (betaBlend a b ξ μ) := by
  have := isProbabilityMeasureBeta ha hb
  exact (Measure.isProbabilityMeasure_map_iff (blend_continuous ξ).measurable.aemeasurable).mpr inferInstance

theorem blend_conull (ha : 0 < a) (hb : 0 < b) [IsFiniteMeasure μ] :
    ∀ᵐ p ∂(betaMeasure a b).prod μ, p ∈ Icc (0 : ℝ) 1 ×ˢ μ.support := by
  rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod μ.isClosed_support.measurableSet)]
  filter_upwards [Measure.support_mem_ae (μ := betaMeasure a b)] with x hx
  rw [beta_support ha hb] at hx
  filter_upwards [μ.support_mem_ae] with y hy
  exact ⟨hx,hy⟩

theorem blend_support (ha : 0 < a) (hb : 0 < b) [IsFiniteMeasure μ]
    (hc : IsCompact μ.support) (ξ : ℂ) :
    (betaBlend a b ξ μ).support = blend ξ '' (Icc (0 : ℝ) 1 ×ˢ μ.support) := by
  have := isProbabilityMeasureBeta ha hb
  have ht := ((isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).prod hc).image (blend_continuous ξ)
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed ht.isClosed
    refine (ae_map_iff (blend_continuous ξ).measurable.aemeasurable ht.measurableSet).mpr ?_
    exact (blend_conull ha hb).mono fun p hp => mem_image_of_mem _ hp
  · rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    rw [Measure.support_eq_forall_isOpen]
    intro u hu ho
    have hm := (blend_continuous ξ).continuousAt.preimage_mem_nhds (ho.mem_nhds hu)
    rw [nhds_prod_eq] at hm
    obtain ⟨v,hv,w,hw,hvw⟩ := mem_prod_iff.mp hm
    have h : x ∈ (betaMeasure a b).support := by rw [beta_support ha hb]; exact hx
    rw [betaBlend,Measure.map_apply (blend_continuous ξ).measurable ho.measurableSet]
    apply lt_of_lt_of_le _ (measure_mono hvw)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos ((Measure.mem_support_iff_forall x).mp h _ hv).ne'
      ((Measure.mem_support_iff_forall y).mp hy _ hw).ne'

theorem blend_hull (ha : 0 < a) (hb : 0 < b) [IsFiniteMeasure μ] {s : Set ℂ}
    (hf : s.Finite) (hs : s.Nonempty) (hm : μ.support = convexHull ℝ s) (ξ : ℂ) :
    (betaBlend a b ξ μ).support = convexHull ℝ (insert ξ s) := by
  rw [blend_support ha hb (hm ▸ hf.isCompact_convexHull ℝ) ξ, hm, convexHull_insert hs,
    convexJoin_singleton_left]
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    refine ⟨y,hy,x,1-x,hx.1,sub_nonneg.mpr hx.2,by ring,?_⟩
    simp [blend,Complex.real_smul]
  · rintro ⟨y,hy,x,u,hx,hu,he,rfl⟩
    refine ⟨(x,y),⟨⟨hx,by linarith⟩,hy⟩,?_⟩
    rw [show u = 1-x by linarith]
    simp [blend,Complex.real_smul]

end HeunSpectralTrees.Periods
