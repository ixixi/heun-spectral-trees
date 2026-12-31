module

public import HeunSpectralTrees.Selection.GlueSegment
public import Mathlib.Topology.Bornology.BoundedOperation
import Mathlib.Tactic.Linarith

/-!
# A Cauchy kernel along a segment
-/

@[expose] public section

open Filter Topology Set Metric MeasureTheory Bornology

namespace HeunSpectralTrees.Selection

variable {x y z : ℂ}

theorem segmentPole_tendsto (x y : ℂ) : Tendsto (segmentPole x y) (cobounded ℂ) (𝓝 0) := by
  have : (cobounded ℂ).IsCountablyGenerated := by
    rw [Metric.cobounded_eq_cocompact,← comap_dist_left_atTop_eq_cocompact (0:ℂ)]
    infer_instance
  obtain ⟨R,hR⟩ := (arcLine_compact x y).isBounded.exists_norm_le
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioc (0:ℝ) 1)) (l := cobounded ℂ)
    (F := fun z s ↦ (y-x) * (1/(z-arcLine x y s))) (f := fun _ ↦ 0) (fun _ ↦ ‖y-x‖)
  rw [integral_zero] at h
  refine h (Eventually.of_forall fun _ ↦ by
    apply Measurable.aestronglyMeasurable; unfold arcLine; fun_prop) ?_ (integrableOn_const measure_Ioc_lt_top.ne) ?_
  · filter_upwards [eventually_cobounded_le_norm (R+1)] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hv := hR _ (arcLine_mem x y (Ioc_subset_Icc_self hs))
    have hn : 1 ≤ ‖u - arcLine x y s‖ := by
      linarith [norm_sub_norm_le u (arcLine x y s)]
    rw [norm_mul,norm_div,norm_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀ hn (norm_nonneg _))
  · filter_upwards with s
    have ht := (tendsto_inv₀_cobounded.comp
      (tendsto_sub_const_cobounded (arcLine x y s))).const_mul (y-x)
    simpa [Function.comp_def,one_div] using ht

theorem segmentPole_derivative (hz : z ∉ segment ℝ x y) :
    HasDerivAt (segmentPole x y) (1/(z-x) - 1/(z-y)) z := by
  have hn (u) (hu : u ∈ segment ℝ x y) : z-u ≠ 0 := sub_ne_zero.mpr fun h ↦ hz (h.symm ▸ hu)
  let d := fun u : ℂ ↦ -(1/(z-u)^2)
  have hd (u) (hu : u ∈ segment ℝ x y) : HasDerivAt (fun v ↦ -(1/(z-v))) (d u) u := by
    simpa only [d,one_div,neg_neg] using! ((hasDerivAt_id' u).const_sub z).fun_inv (hn u hu) |>.neg
  have hc : ContinuousOn d (segment ℝ x y) :=
    (continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
      (fun u hu ↦ pow_ne_zero _ (hn u hu))).neg
  have he := arcLine_fundamental hd hc
  rw [neg_sub_neg] at he
  rw [← he]
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp
    (arcLine_compact x y).isClosed.isOpen_compl z hz
  have hb (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) (u : ℂ) (hu : u ∈ ball z (r/2)) :
      r/2 ≤ ‖u - arcLine x y s‖ := by
    have h : r ≤ dist (arcLine x y s) z := le_of_not_gt fun h ↦
      hr' (mem_ball.mpr h) (arcLine_mem x y (Ioc_subset_Icc_self hs))
    have h' := mem_ball.mp hu
    rw [← dist_eq_norm,dist_comm u]
    linarith [dist_triangle (arcLine x y s) u z]
  have hi : IntegrableOn (fun s ↦ (y-x) * (1/(z-arcLine x y s))) (Ioc (0:ℝ) 1) := by
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    exact continuousOn_const.mul (continuousOn_const.div
      (continuousOn_const.sub (arcLine_continuous x y).continuousOn)
      (fun _ hs ↦ hn _ (arcLine_mem x y hs)))
  have hr₂ := half_pos hr
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u s ↦ (y-x)*(1/(u-arcLine x y s)))
    (F' := fun u s ↦ (y-x)*(-(1/(u-arcLine x y s)^2)))
    (bound := fun _ ↦ ‖y-x‖*(1/(r/2)^2)) (ball_mem_nhds z hr₂)
    (.of_forall fun _ ↦ by apply Measurable.aestronglyMeasurable; unfold arcLine; fun_prop) hi
    (by apply Measurable.aestronglyMeasurable; unfold arcLine; fun_prop) ?_ (integrableOn_const measure_Ioc_lt_top.ne) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    intro u hu
    rw [norm_mul,norm_neg,norm_div,norm_one,norm_pow]
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (sq_pos_of_pos hr₂) (pow_le_pow_left₀ hr₂.le (hb s hs u hu) 2))
      (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    intro u hu
    have hn := norm_pos_iff.mp (hr₂.trans_le (hb s hs u hu))
    simpa only [neg_div,one_div] using! (((hasDerivAt_id' u).sub_const (arcLine x y s)).fun_inv hn).const_mul (y-x)

end HeunSpectralTrees.Selection
