module

public import HeunSpectralTrees.Finite.HighSchwarzMajorant

@[expose] public section

/-! # The continuous primitive on the closed half-strip -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

variable {k : ℕ} {r : ℝ} {z : ℂ}

theorem D_trace (hk : 0 < k) (hz : z ∈ enclosed k) (hx : z.re ≠ 0) :
    ContinuousWithinAt (D k r) (enclosed k) z := by
  rcases lt_or_gt_of_ne hx with h|h
  · have hh : ContinuousAt (core k) z := by unfold core; fun_prop
    have hl := hh.clog (show core k z ∈ slitPlane from Or.inl (core_left hk h))
    exact (continuousAt_const.mul
      (continuousAt_id.sub (hl.div_const (k:ℂ))).cexp).continuousWithinAt
  have hh : ContinuousAt (fun w => core k (-w)) z := by unfold core; fun_prop
  have hl := hh.clog (show core k (-z) ∈ slitPlane from
    Or.inl (core_left hk (by simpa)))
  refine ContinuousWithinAt.congr_of_eventuallyEq
    (f := fun w => (r:ℂ)*exp (-(log (core k (-w))/k)))
    (continuousAt_const.mul (hl.div_const (k:ℂ)).neg.cexp).continuousWithinAt
    ?_ (D_right hk hz h)
  filter_upwards [eventually_mem_nhdsWithin,continuous_re.continuousWithinAt
    (lt_mem_nhds h)] with w hw hw'
  exact D_right hk hw hw'

theorem U_continuous (hk : 1 < k) (hr : 0 < r) : ContinuousOn (U k r) (enclosed k) := by
  intro z hz
  let f := fun w : ℂ => (Iic w.re).indicator (Low.lineAt (D k r) w.im)
  have he : U k r = fun w : ℂ => ∫ t, f w t := by
    funext w
    exact (integral_indicator measurableSet_Iic).symm
  obtain ⟨M,hM,hm⟩ := D_bound hk hr (z.re+1)
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => |M t|) ?_ ?_ hM.abs ?_
  · exact Eventually.of_forall fun w =>
      ((D_measurable k r w.im).indicator measurableSet_Iic).aestronglyMeasurable
  · filter_upwards [continuous_re.continuousWithinAt (gt_mem_nhds
      (show z.re < z.re+1 by linarith))] with w hw
    filter_upwards [(ae_restrict_iff' measurableSet_Iic).mp (hm w.im)] with t ht
    by_cases ha : t ∈ Iic w.re
    · rw [show f w t = _ from indicator_of_mem ha _]
      exact le_trans (ht ((mem_Iic.mp ha).trans (show w.re < z.re+1 from hw).le)) (le_abs_self _)
    simp [f,indicator_of_notMem ha]
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 from ae_iff.mpr (by simp),
    show ∀ᵐ t : ℝ, t ≠ z.re from ae_iff.mpr (by simp)] with t ht ht'
  rcases lt_or_gt_of_ne ht' with h | h
  · have hw (x : ℂ) (h : x ∈ enclosed k) : (t:ℂ)+x.im*I ∈ enclosed k := by
      simpa [enclosed] using h
    have hct := D_trace (r := r) (by omega : 0 < k) (hw z hz)
      (by simpa)
    have ht₁ := hct.comp (f := fun x : ℂ => (t:ℂ)+x.im*I)
      (s := enclosed k) (by fun_prop) (fun x hx => hw x hx)
    rw [show f z t = _ from indicator_of_mem (show t ∈ Iic z.re from h.le) _]
    apply ht₁.tendsto.congr'
    filter_upwards [continuous_re.continuousWithinAt (lt_mem_nhds h)] with w hw'
    exact (indicator_of_mem (show t ∈ Iic w.re from (show t < w.re from hw').le) (Low.lineAt (D k r) w.im)).symm
  rw [show f z t = _ from indicator_of_notMem (show t ∉ Iic z.re from h.not_ge) _]
  apply tendsto_const_nhds.congr'
  filter_upwards [continuous_re.continuousWithinAt (gt_mem_nhds h)] with w hw'
  exact (indicator_of_notMem (show t ∉ Iic w.re from (show w.re < t from hw').not_ge) (Low.lineAt (D k r) w.im)).symm

end
end HeunSpectralTrees.Finite.High.Strip
