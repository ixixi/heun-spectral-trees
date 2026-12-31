module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-! # Direct integration of a holomorphic form on a star-convex open set -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Set Filter Metric MeasureTheory
open scoped Topology

variable {F D : ℂ → ℝ → ℂ} {U : Set ℂ} {z : ℂ}

theorem compact_integral_derivative (hU : IsOpen U) (hz : z ∈ U)
    (hc : ∀ w ∈ U, ContinuousOn (F w) (Icc 0 1))
    (hg : ContinuousOn (Function.uncurry D) (U ×ˢ Icc 0 1))
    (hd : ∀ w ∈ U, ∀ t ∈ Icc 0 1, HasDerivAt (fun u => F u t) (D w t) w) :
    HasDerivAt (fun w => ∫ t in (0:ℝ)..1, F w t) (∫ t in (0:ℝ)..1, D z t) z := by
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
  have hK := (isCompact_closedBall z r).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hg.mono (prod_mono h (Subset.refl _)))
  have hm : ContinuousOn (D z) (Icc 0 1) := hg.comp
    ((continuous_const.prodMk continuous_id).continuousOn) (fun _ ht => ⟨hz,ht⟩)
  have hi (w) (hw : w ∈ U) : IntegrableOn (F w) (Ioc 0 1) :=
    ((hc w hw).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hi' : IntegrableOn (D z) (Ioc 0 1) :=
    (hm.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  simp only [intervalIntegral.integral_of_le zero_le_one]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (bound := fun _ => C) (closedBall_mem_nhds z hr) ?_ (hi z hz) hi'.aestronglyMeasurable
    ?_ (integrableOn_const measure_Ioc_lt_top.ne) ?_).2
  · filter_upwards [hU.mem_nhds hz] with w hw using (hi w hw).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht w hw
    exact hC (w,t) ⟨hw,Ioc_subset_Icc_self ht⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht w hw
    exact hd w (h hw) t (Ioc_subset_Icc_self ht)

def primitiveLine (a w : ℂ) (t : ℝ) := a + (t:ℂ)*(w-a)

theorem primitiveLine_mem {a w : ℂ} {t : ℝ} (h : StarConvex ℝ a U) (hw : w ∈ U)
    (ht : t ∈ Icc (0:ℝ) 1) : primitiveLine a w t ∈ U := by
  have he : primitiveLine a w t = (1-t) • a + t • w := by
    rw [primitiveLine,Complex.real_smul,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [he]
  exact h hw (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

theorem star_primitive {a : ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (h : StarConvex ℝ a U)
    (hf : DifferentiableOn ℂ f U) : Complex.IsExactOn f U := by
  let F := fun w t => (w-a)*f (primitiveLine a w t)
  let D := fun w t => f (primitiveLine a w t) +
    (w-a) * (deriv f (primitiveLine a w t) * (t:ℂ))
  have hc (w : ℂ) (hw : w ∈ U) : ContinuousOn (F w) (Icc 0 1) :=
    continuousOn_const.mul (hf.continuousOn.comp
      (show Continuous (primitiveLine a w) by unfold primitiveLine; fun_prop).continuousOn
      (fun _ ht => primitiveLine_mem h hw ht))
  have hg : ContinuousOn (Function.uncurry D) (U ×ˢ Icc 0 1) := by
    have hh : Continuous (fun p : ℂ × ℝ => primitiveLine a p.1 p.2) := by
      unfold primitiveLine; fun_prop
    have hu : MapsTo (fun p : ℂ × ℝ => primitiveLine a p.1 p.2) (U ×ˢ Icc 0 1) U :=
      fun _ hu => primitiveLine_mem h hu.1 hu.2
    exact (hf.continuousOn.comp hh.continuousOn hu).add
      ((continuous_fst.sub continuous_const).continuousOn.mul
        (((hf.deriv hU).continuousOn.comp hh.continuousOn hu).mul
          (Complex.continuous_ofReal.comp continuous_snd).continuousOn))
  have hd (w : ℂ) (hw : w ∈ U) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun u => F u t) (D w t) w := by
    have h₁ : HasDerivAt (fun u => primitiveLine a u t) (t:ℂ) w := by
      simpa only [mul_one] using! ((((hasDerivAt_id' w).sub_const a).const_mul (t:ℂ)).const_add a)
    have h₂ := hf.differentiableAt (hU.mem_nhds (primitiveLine_mem h hw ht))
    simpa only [one_mul] using! (((hasDerivAt_id' w).sub_const a).mul (h₂.hasDerivAt.comp w h₁))
  refine ⟨fun w => ∫ t in (0:ℝ)..1, F w t,?_⟩
  intro w hw
  have h₁ := compact_integral_derivative hU hw hc hg hd
  let g := fun t : ℝ => (t:ℂ)*f (primitiveLine a w t)
  have h₂ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt g (D w t) t := by
    have hl : HasDerivAt (primitiveLine a w) (w-a) t := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using!
        (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w-a)).const_add a)
    have hd' := hf.differentiableAt (hU.mem_nhds (primitiveLine_mem h hw ht))
    have hh := (Complex.ofRealCLM.hasDerivAt (x := t)).mul (hd'.hasDerivAt.comp t hl)
    convert! hh using 1
    simp only [D,Complex.ofRealCLM_apply,Complex.ofReal_one,Function.comp_apply]
    ring
  have h₃ : ContinuousOn (D w) (Icc 0 1) := hg.comp
    ((continuous_const.prodMk continuous_id).continuousOn) (fun _ ht => ⟨hw,ht⟩)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := g) (f' := D w) (a := 0) (b := 1)
    (by rw [uIcc_of_le zero_le_one]; exact h₂) (h₃.intervalIntegrable_of_Icc zero_le_one)
  simp only [g,primitiveLine,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,
    add_sub_cancel,sub_zero] at he
  rwa [he] at h₁

end HeunSpectralTrees.Geometry
