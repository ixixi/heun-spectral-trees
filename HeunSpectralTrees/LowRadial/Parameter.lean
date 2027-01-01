module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

/-! # A fixed integrable weight and an analytic factor on a compact interval -/

namespace HeunSpectralTrees.LowRadial
open MeasureTheory Set Filter Topology ContinuousLinearMap
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set E} {G : E × ℂ → ℂ}

def sectionDerivative (G : E × ℂ → ℂ) (p : E × ℝ) : E →L[ℂ] ℂ :=
  (fderiv ℂ G (p.1,(p.2:ℂ))).comp (inl ℂ E ℂ)


theorem section_deriv {x : E} {t : ℝ} (ha : AnalyticAt ℂ G (x,(t:ℂ))) :
    HasFDerivAt (fun y => G (y,(t:ℂ))) (sectionDerivative G (x,t)) x :=
  ha.differentiableAt.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x (t:ℂ))

theorem sections_continuous (ha : ∀ x ∈ U, ∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℂ G (x,(t:ℂ))) :
    ContinuousOn (sectionDerivative G) (U ×ˢ Icc (0:ℝ) 1) ∧
    ContinuousOn (fun p : E × ℝ => G (p.1,(p.2:ℂ))) (U ×ˢ Icc (0:ℝ) 1) := by
  have hc : Continuous (fun p : E × ℝ => (p.1,(p.2:ℂ))) := by fun_prop
  constructor
  · rintro ⟨x,t⟩ ⟨hx,ht⟩
    have ha' : ContDiffAt ℂ 1 G (x,(t:ℂ)) := (ha x hx t ht).contDiffAt
    have hf := (ha'.continuousAt_fderiv one_ne_zero).comp_of_eq (hc.continuousAt (x := (x,t))) rfl
    exact (hf.clm_comp continuousAt_const).continuousWithinAt
  · rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ((ha x hx t ht).continuousAt.comp_of_eq (hc.continuousAt (x := (x,t))) rfl).continuousWithinAt

theorem integral_weighted [LocallyCompactSpace E] (hU : IsOpen U)
    (ha : ∀ x ∈ U, ∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℂ G (x,(t:ℂ)))
    {w : ℝ → ℂ} (hw : IntegrableOn w (Ioo 0 1)) :
    DifferentiableOn ℂ (fun x => ∫ t in Ioo (0:ℝ) 1, w t * G (x,(t:ℂ))) U := by
  intro x hx
  obtain ⟨K,hK,hxK,hKU⟩ := exists_compact_subset hU hx
  have hs : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hxK
  have hj := hK.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
  have hsub : K ×ˢ Icc (0:ℝ) 1 ⊆ U ×ˢ Icc (0:ℝ) 1 := prod_mono hKU Subset.rfl
  obtain ⟨hd,hg⟩ := sections_continuous ha
  obtain ⟨C,hC⟩ := hj.exists_bound_of_continuousOn (hd.mono hsub)
  obtain ⟨D,hD⟩ := hj.exists_bound_of_continuousOn (hg.mono hsub)
  have hc (y) (hy : y ∈ U) :
      MapsTo (fun t : ℝ => (y,t)) (Ioo (0:ℝ) 1) (U ×ˢ Icc (0:ℝ) 1) :=
    fun _ ht => ⟨hy,Ioo_subset_Icc_self ht⟩
  have hm (y) (hy : y ∈ U) :
      AEStronglyMeasurable (fun t : ℝ => w t * G (y,(t:ℂ))) (volume.restrict (Ioo 0 1)) :=
    hw.aestronglyMeasurable.mul ((hg.comp (by fun_prop) (hc y hy)).aestronglyMeasurable
      measurableSet_Ioo)
  have he := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))
  have hi : IntegrableOn (fun t : ℝ => w t * G (x,(t:ℂ))) (Ioo 0 1) := by
    refine (hw.norm.mul_const D).mono' (hm x hx) ?_
    filter_upwards [he] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hD (x,t) ⟨mem_of_mem_nhds hs,Ioo_subset_Icc_self ht⟩)
      (norm_nonneg _)
  have hmd : AEStronglyMeasurable (fun t => w t • sectionDerivative G (x,t))
      (volume.restrict (Ioo 0 1)) :=
    hw.aestronglyMeasurable.smul ((hd.comp (by fun_prop) (hc x hx)).aestronglyMeasurable
      measurableSet_Ioo)
  apply DifferentiableAt.differentiableWithinAt
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
    (F := fun y t => w t * G (y,(t:ℂ))) (F' := fun y t => w t • sectionDerivative G (y,t))
    hs (Filter.eventually_of_mem (hU.mem_nhds hx) hm) hi hmd ?_ (hw.norm.mul_const C) ?_).differentiableAt
  · filter_upwards [he] with t ht
    intro y hy
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC (y,t) ⟨hy,Ioo_subset_Icc_self ht⟩) (norm_nonneg _)
  · filter_upwards [he] with t ht
    intro y hy
    exact (section_deriv (ha y (hKU hy) t (Ioo_subset_Icc_self ht))).const_smul (w t)

end
end HeunSpectralTrees.LowRadial
