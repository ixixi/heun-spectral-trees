module

public import HeunSpectralTrees.Selection.GlueSegment
public import HeunSpectralTrees.Selection.GlueContour
import Mathlib.Tactic.Ring

/-!
# Testing the segment kernel away from the support of a test derivative
-/

@[expose] public section

open Filter Topology Set Metric MeasureTheory

namespace HeunSpectralTrees.Selection

variable {x y : ℂ} {f p : ℂ → ℂ}

theorem segmentPole_test (hf : AnalyticOnNhd ℂ f (segment ℝ x y))
    (hc : HasCompactSupport p) (hp : ContDiff ℝ 1 p)
    (he : ∀ z ∈ segment ℝ x y, p =ᶠ[𝓝 z] f) :
    (∫ z, segmentPole x y z * complexBar p z) = -((2*Real.pi:ℝ):ℂ)*segmentStep x y f := by
  let K := tsupport (complexBar p)
  let g (z : ℂ) (s : ℝ) := (y-x) * (1/(z-arcLine x y s)) * complexBar p z
  have hk : IsCompact K := complexBar_compact hc
  have hK (z) (hz : z ∈ segment ℝ x y) : z ∉ K :=
    notMem_tsupport_iff_eventuallyEq.mpr (bar_eq_near (hf z hz) (he z hz))
  have hi : Integrable (Function.uncurry g) ((volume.restrict K).prod
      (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    apply IntegrableOn.mono_set _ (Set.prod_mono (Subset.refl K) Ioc_subset_Icc_self)
    refine ContinuousOn.integrableOn_compact (hk.prod isCompact_Icc) ?_
    have hd : Continuous (fun w : ℂ × ℝ ↦ w.1 - arcLine x y w.2) :=
      continuous_fst.sub ((arcLine_continuous x y).comp continuous_snd)
    exact (continuousOn_const.mul (continuousOn_const.div hd.continuousOn (fun w hw ↦
      sub_ne_zero.mpr fun h ↦ hK w.1 (h.symm ▸ arcLine_mem x y hw.2) hw.1))).mul
      ((complexBar_continuous hp).comp continuous_fst).continuousOn
  have hswap := integral_integral_swap (f := g) hi
  calc
    _ = ∫ z in K, ∫ s in Ioc (0:ℝ) 1, g z s := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · simp only [g,integral_mul_const,segmentPole,segmentStep]
      · intro z hz
        simp [g,image_eq_zero_of_notMem_tsupport hz]
    _ = ∫ s in Ioc (0:ℝ) 1, ∫ z in K, g z s := hswap
    _ = _ := by
      rw [segmentStep,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · simp only [g,mul_assoc (y-x),integral_const_mul,complex_test_pole hc hp]
        rw [(he _ (arcLine_mem x y (Ioc_subset_Icc_self hs))).self_of_nhds]
        ring
      · intro z hz
        simp [g,image_eq_zero_of_notMem_tsupport hz]

end HeunSpectralTrees.Selection
