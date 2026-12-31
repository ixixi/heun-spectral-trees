module

public import HeunSpectralTrees.Periods.UniformRoots
public import HeunSpectralTrees.Periods.Arm
public import HeunSpectralTrees.Periods.Blend
public import HeunSpectralTrees.Periods.StarCoefficients
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A product law with support exactly the k radii -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open MeasureTheory ProbabilityTheory Polynomial Filter Set
open scoped Topology Real

variable {k : ℕ}

theorem product_support {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ.prod ν).support = μ.support ×ˢ ν.support := by
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed (μ.isClosed_support.prod ν.isClosed_support)
    refine (Measure.ae_prod_mem_iff_ae_ae_mem
      (μ.isClosed_support.measurableSet.prod ν.isClosed_support.measurableSet)).mpr ?_
    filter_upwards [μ.support_mem_ae] with x hx
    filter_upwards [ν.support_mem_ae] with y hy
    exact ⟨hx,hy⟩
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [Measure.mem_support_iff_forall]
    intro s hs
    rw [nhds_prod_eq] at hs
    obtain ⟨u,hu,v,hv,huv⟩ := mem_prod_iff.mp hs
    apply lt_of_lt_of_le _ (measure_mono huv)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos ((Measure.mem_support_iff_forall x).mp hx _ hu).ne'
      ((Measure.mem_support_iff_forall y).mp hy _ hv).ne'

def radialSample (k : ℕ) (p : ℝ × ℝ) : ℂ := ↑(p.1 * p.2 ^ (k:ℝ)⁻¹)
def starSample (k : ℕ) (p : ℂ × ℝ × ℝ) : ℂ := p.1 * radialSample k p.2

def radialInput (k : ℕ) : Measure (ℝ × ℝ) :=
  (betaMeasure 1 (k:ℝ)⁻¹).prod (betaMeasure (k:ℝ)⁻¹ (1-(k:ℝ)⁻¹))

def starInput (k : ℕ) : Measure (ℂ × ℝ × ℝ) := (directionLaw k).prod (radialInput k)

def starLaw (k : ℕ) : Measure ℂ := (starInput k).map (starSample k)

@[fun_prop] theorem radialSample_continuous (k : ℕ) : Continuous (radialSample k) := by
  unfold radialSample
  exact Complex.continuous_ofReal.comp (continuous_fst.mul
    (continuous_snd.rpow_const fun _ => .inr (by positivity)))

@[fun_prop] theorem starSample_continuous (k : ℕ) : Continuous (starSample k) :=
  continuous_fst.mul ((radialSample_continuous k).comp continuous_snd)

theorem star_parameters (hk : 2 ≤ k) : 0 < (k:ℝ)⁻¹ ∧ 0 < 1-(k:ℝ)⁻¹ := by
  have h : (1:ℝ) < k := by exact_mod_cast (show 1 < k from hk)
  exact ⟨by positivity,sub_pos.mpr (inv_lt_one_of_one_lt₀ h)⟩

theorem radial_probability (hk : 2 ≤ k) : IsProbabilityMeasure (radialInput k) := by
  obtain ⟨ha,hb⟩ := star_parameters hk
  have := isProbabilityMeasureBeta zero_lt_one ha
  have := isProbabilityMeasureBeta ha hb
  unfold radialInput
  infer_instance

theorem star_input_probability (hk : 2 ≤ k) : IsProbabilityMeasure (starInput k) := by
  have := direction_probability (by omega : 0 < k)
  have := radial_probability hk
  unfold starInput
  infer_instance

theorem star_probability (hk : 2 ≤ k) : IsProbabilityMeasure (starLaw k) := by
  have := star_input_probability hk
  exact (Measure.isProbabilityMeasure_map_iff
    (starSample_continuous k).measurable.aemeasurable).mpr inferInstance

theorem star_input_support (hk : 2 ≤ k) :
    (starInput k).support = (rootDirections k : Set ℂ) ×ˢ
      (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
  have hk' : 0 < k := by omega
  obtain ⟨ha,hb⟩ := star_parameters hk
  have := direction_probability hk'
  have := radial_probability hk
  have := isProbabilityMeasureBeta zero_lt_one ha
  have := isProbabilityMeasureBeta ha hb
  rw [starInput,product_support,direction_support hk',radialInput,product_support,
    beta_support zero_lt_one ha,beta_support ha hb]

theorem star_image (hk : 2 ≤ k) : starSample k '' (starInput k).support = radialStar k := by
  rw [star_input_support hk]
  have hk' : 0 < k := by omega
  ext t
  constructor
  · rintro ⟨⟨ζ,x,y⟩,⟨hζ,hx,hy⟩,rfl⟩
    refine ⟨ζ,(direction_mem hk' _).mp hζ,?_⟩
    rw [segment_eq_image]
    refine ⟨x*y^(k:ℝ)⁻¹,⟨mul_nonneg hx.1 (Real.rpow_nonneg hy.1 _),
      (mul_le_of_le_one_left (Real.rpow_nonneg hy.1 _) hx.2).trans
        (Real.rpow_le_one hy.1 hy.2 (by positivity))⟩,?_⟩
    simp only [starSample,radialSample,smul_zero,zero_add,Complex.real_smul,mul_comm]
  · rintro ⟨ζ,hζ,ht⟩
    rw [segment_eq_image] at ht
    obtain ⟨x,hx,rfl⟩ := ht
    refine ⟨(ζ,x,1),⟨(direction_mem hk' _).mpr hζ,hx,zero_le_one,le_rfl⟩,?_⟩
    simp [starSample,radialSample,Complex.real_smul,mul_comm]

theorem star_compact (hk : 2 ≤ k) : IsCompact (radialStar k) := by
  rw [← star_image hk,star_input_support hk]
  exact ((rootDirections k).finite_toSet.isCompact.prod
    (isCompact_Icc.prod isCompact_Icc)).image (starSample_continuous k)

theorem star_support (hk : 2 ≤ k) : (starLaw k).support = radialStar k := by
  have hf := starSample_continuous k
  have hc := star_compact hk
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed hc.isClosed
    rw [starLaw,mem_ae_map_iff hf.aemeasurable hc.measurableSet]
    filter_upwards [(starInput k).support_mem_ae] with p hp
    rw [mem_preimage,← star_image hk]
    exact mem_image_of_mem _ hp
  · have h : starSample k ⁻¹' (starLaw k).support ∈ ae (starInput k) :=
      (mem_ae_map_iff hf.aemeasurable Measure.isClosed_support.measurableSet).mp
        Measure.support_mem_ae
    rw [← star_image hk]
    exact image_subset_iff.mpr (Measure.support_subset_of_isClosed
      (Measure.isClosed_support.preimage hf) h)

end HeunSpectralTrees.Periods
