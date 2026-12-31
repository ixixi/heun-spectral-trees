module

public import HeunSpectralTrees.Geometry.PlaneDistance
public import HeunSpectralTrees.Geometry.LocalCompare
import Mathlib.Tactic.Linarith

/-! # Comparing distances in two local models under a similarity -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial MeasureTheory Filter Set Metric
open scoped Topology Interval

variable {k : ℕ} {Q P : Polynomial ℂ} {t u z w a b : ℂ} {C ε : ℝ}

/-- The comparison is only needed along the actual curve. -/
theorem affine_cost {T : ℝ} {v : ℝ → ℂ} (hT : 0 ≤ T)
    (hv : IntervalIntegrable v volume 0 T)
    (hf : IntervalIntegrable (speed k Q t z v) volume 0 T)
    (h : ∀ s ∈ Icc 0 T, density k P u (a+b*position z v s) * ‖b‖ ≤
      C * density k Q t (position z v s)) :
    distanceTo k P u (a+b*z) {a+b*position z v T} ≤
      C * ∫ s in (0:ℝ)..T, speed k Q t z v s := by
  let V := fun s => b*v s
  have hv' : IntervalIntegrable V volume 0 T := hv.const_mul b
  have hp := (position_continuousOn (a+b*z) hT hv').mono Ioc_subset_Icc_self
  have hρ : Measurable (density k P u) := by
    have hq : Measurable (fun x => P.eval x) := P.continuous.measurable
    unfold density
    fun_prop
  have hmeas : AEStronglyMeasurable (speed k P u (a+b*z) V) (volume.restrict (Ioc 0 T)) :=
    (hρ.comp_aemeasurable (hp.aemeasurable measurableSet_Ioc)).aestronglyMeasurable.mul
      hv'.aestronglyMeasurable.norm
  have he (s) : position (a+b*z) V s = a+b*position z v s := by
    unfold position V
    rw [intervalIntegral.integral_const_mul,mul_add,add_assoc]
  have hle (s : ℝ) (hs : s ∈ Icc 0 T) :
      speed k P u (a+b*z) V s ≤ C * speed k Q t z v s := by
    unfold speed
    rw [he,show V s = b*v s from rfl,norm_mul,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h _ hs) (norm_nonneg _)
  have hi : IntervalIntegrable (speed k P u (a+b*z) V) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    apply Integrable.mono' (hf.const_mul C).1 hmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ speed k P u (a+b*z) V s from
      mul_nonneg (density_nonneg _ _ _ _) (norm_nonneg _))]
    exact hle s (Ioc_subset_Icc_self hs)
  have hcost := subarc_cost hv' hi le_rfl hT le_rfl
  rw [position_zero,he] at hcost
  rw [← intervalIntegral.integral_const_mul]
  exact (distanceTo_le k P u hcost).trans
    (intervalIntegral.integral_mono_on hT hi (hf.const_mul C) hle)

/-- Control on a ball of the source suffices for endpoints inside it. -/
theorem affine_source (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hc : 0 < C)
    (h : ∀ y, distanceTo k Q t z {y} < ε →
      density k P u (a+b*y) * ‖b‖ ≤ C * density k Q t y)
    (hw : distanceTo k Q t z {w} < ε) :
    distanceTo k P u (a+b*z) {a+b*w} ≤ C * distanceTo k Q t z {w} := by
  by_contra! hbad
  have hl := lt_min hw ((lt_div_iff₀' hc).mpr hbad)
  obtain ⟨c,ha,ha'⟩ := exists_lt_of_csInf_lt (plane_pathCosts_nonempty hk hQ hm t z w) hl
  obtain ⟨T,v,hT,hv,hfin,hf,he⟩ := ha
  have hfinish : position z v T = w := mem_singleton_iff.mp hfin
  change IntervalIntegrable (speed k Q t z v) volume 0 T at hf
  have hle := affine_cost (P := P) (u := u) (a := a) (b := b) (C := C)
    hT hv hf (fun s hs => h _
      (((distanceTo_prefix hv hf hs).trans_eq he.symm).trans_lt (lt_min_iff.mp ha').1))
  rw [hfinish] at hle
  exact ((lt_div_iff₀' hc).mp (lt_min_iff.mp ha').2).not_ge
    (hle.trans_eq (congrArg (fun d => C*d) he.symm))

theorem stop_before_level {f : ℝ → ℝ} {T B : ℝ} (hT : 0 ≤ T)
    (h₁ : ContinuousOn f (Icc 0 T)) (hz : f 0 < ε)
    (h₂ : ∀ s ∈ Icc 0 T, (∀ x ∈ Icc 0 s, f x ≤ ε) → f s ≤ B)
    (h₃ : B < ε) : f T ≤ B := by
  have h₅ : ∀ x ∈ Icc 0 T, f x ≤ ε := by
    intro x hx
    by_contra! h₆
    have hcompact : IsCompact (Icc 0 T ∩ f ⁻¹' {ε}) :=
      isCompact_Icc.of_isClosed_subset
        (h₁.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    have hn : (Icc 0 T ∩ f ⁻¹' {ε}).Nonempty := by
      obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc hx.1
        (h₁.mono (Icc_subset_Icc le_rfl hx.2)) (show ε ∈ Icc (f 0) (f x) from ⟨hz.le,h₆.le⟩)
      exact ⟨s,⟨⟨hs.1,hs.2.trans hx.2⟩,hs'⟩⟩
    obtain ⟨s,⟨hs,hs'⟩,hle⟩ := hcompact.exists_isLeast hn
    change f s = ε at hs'
    apply h₃.not_ge
    rw [← hs']
    apply h₂ s hs
    intro y hy
    by_contra! h₇
    obtain ⟨q,hq,hq'⟩ := intermediate_value_Icc hy.1
      (h₁.mono (Icc_subset_Icc le_rfl (hy.2.trans hs.2)))
      (show ε ∈ Icc (f 0) (f y) from ⟨hz.le,h₇.le⟩)
    have hq₁ := hle (show q ∈ Icc 0 T ∩ f ⁻¹' {ε} from
      ⟨⟨hq.1,hq.2.trans (hy.2.trans hs.2)⟩,hq'⟩)
    exact h₇.ne (hq'.symm.trans (congrArg f (le_antisymm hq.2 (hy.2.trans hq₁))))
  exact h₂ T (right_mem_Icc.mpr hT) h₅

theorem affine_composed_continuous (hk : 0 < k) (hP : P ≠ 0)
    (hn : ∀ z, P.rootMultiplicity z < k) (u a b z : ℂ)
    {T : ℝ} {v : ℝ → ℂ} (hT : 0 ≤ T) (hv : IntervalIntegrable v volume 0 T) :
    ContinuousOn (fun s => distanceTo k P u (a+b*z) {a+b*position z v s}) (Icc 0 T) := by
  let D := fun w : ℂ => distanceTo k P u (a+b*z) {w}
  have hc : Continuous D :=
    (plane_continuous_distanceTo hk hP hn u).comp (continuous_const.prodMk continuous_id)
  have hpos : ContinuousOn (fun s => a+b*position z v s) (Icc 0 T) :=
    continuousOn_const.add (continuousOn_const.mul (position_continuousOn z hT hv))
  have h := hc.comp_continuousOn hpos
  simpa only [Function.comp_def,D] using h

theorem affine_prefix (hc : 0 < C)
    (h : ∀ y, distanceTo k P u (a+b*z) {a+b*y} ≤ ε →
      density k P u (a+b*y) * ‖b‖ ≤ C * density k Q t y)
    {T : ℝ} {v : ℝ → ℂ} (hT : 0 ≤ T) (hv : IntervalIntegrable v volume 0 T)
    (hf : IntervalIntegrable (speed k Q t z v) volume 0 T)
    (s : ℝ) (hs : s ∈ Icc 0 T)
    (hh : ∀ x ∈ Icc 0 s, distanceTo k P u (a+b*z) {a+b*position z v x} ≤ ε) :
    distanceTo k P u (a+b*z) {a+b*position z v s} ≤ C * ∫ y in (0:ℝ)..T, speed k Q t z v y := by
  have hsub : [[(0:ℝ),s]] ⊆ [[(0:ℝ),T]] := by
    rw [uIcc_of_le hs.1,uIcc_of_le hT]
    exact Icc_subset_Icc le_rfl hs.2
  have hle := affine_cost (k := k) (Q := Q) (t := t) (z := z) (v := v) (P := P) (u := u) (a := a) (b := b) (C := C)
    hs.1 (hv.mono_set hsub) (hf.mono_set hsub) (fun x hx => h (position z v x) (hh x hx))
  have hnon := fun y => mul_nonneg (density_nonneg k Q t (position z v y)) (norm_nonneg (v y))
  have hlt := intervalIntegral.integral_mono_interval (f := speed k Q t z v)
    le_rfl hs.1 hs.2 (Eventually.of_forall hnon) hf
  exact hle.trans (mul_le_mul_of_nonneg_left hlt hc.le)

theorem affine_target_path (hk : 0 < k) (hP : P ≠ 0)
    (hn : ∀ z, P.rootMultiplicity z < k) (hc : 0 < C) (he : 0 < ε)
    (h : ∀ y, distanceTo k P u (a+b*z) {a+b*y} ≤ ε →
      density k P u (a+b*y) * ‖b‖ ≤ C * density k Q t y)
    {T : ℝ} {v : ℝ → ℂ} (hT : 0 ≤ T) (hv : IntervalIntegrable v volume 0 T)
    (hf : IntervalIntegrable (speed k Q t z v) volume 0 T)
    (h₃ : C * (∫ y in (0:ℝ)..T, speed k Q t z v y) < ε) :
    distanceTo k P u (a+b*z) {a+b*position z v T} ≤ C * ∫ y in (0:ℝ)..T, speed k Q t z v y := by
  let f := fun s => distanceTo k P u (a+b*z) {a+b*position z v s}
  have h₁ : ContinuousOn f (Icc 0 T) := affine_composed_continuous hk hP hn u a b z hT hv
  have h₂ := affine_prefix hc h hT hv hf
  have hz : f 0 < ε := by unfold f; rw [position_zero,distanceTo_self]; exact he
  exact stop_before_level (f := f) (T := T) (B := C * ∫ y in (0:ℝ)..T, speed k Q t z v y) hT h₁ hz h₂ h₃

/-- Control on a ball of the target yields a bound truncated at its radius. -/
theorem affine_target (hk : 0 < k) (hQ : Q ≠ 0) (hP : P ≠ 0)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hn : ∀ z, P.rootMultiplicity z < k)
    (hc : 0 < C) (he : 0 < ε)
    (h : ∀ y, distanceTo k P u (a+b*z) {a+b*y} ≤ ε →
      density k P u (a+b*y) * ‖b‖ ≤ C * density k Q t y) (w : ℂ) :
    min ε (distanceTo k P u (a+b*z) {a+b*w}) ≤ C * distanceTo k Q t z {w} := by
  by_contra! hbad
  obtain ⟨c,ha,ha'⟩ := exists_lt_of_csInf_lt (plane_pathCosts_nonempty hk hQ hm t z w)
    ((lt_div_iff₀' hc).mpr hbad)
  obtain ⟨T,v,hT,hv,hfin,hf,heq⟩ := ha
  have hfinish : position z v T = w := mem_singleton_iff.mp hfin
  change IntervalIntegrable (speed k Q t z v) volume 0 T at hf

  change c = ∫ s in (0:ℝ)..T, speed k Q t z v s at heq
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp ((lt_div_iff₀' hc).mp ha')
  rw [heq] at h₃ h₄
  have h₅ := affine_target_path hk hP hn hc he h hT hv hf h₃
  rw [hfinish] at h₅
  exact h₄.not_ge h₅

end HeunSpectralTrees.Geometry
