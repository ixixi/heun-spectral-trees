module

public import HeunSpectralTrees.Geometry.FlatLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Local comparison for different leading polynomials -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial MeasureTheory Filter Set Metric
open scoped Topology Interval

variable {k : ℕ} {Q P : Polynomial ℂ} {t u z w : ℂ} {C ε : ℝ}

theorem switch_cost {T : ℝ} {v : ℝ → ℂ} (hT : 0 ≤ T)
    (hv : IntervalIntegrable v volume 0 T)
    (hf : IntervalIntegrable (speed k Q t z v) volume 0 T)
    (h : ∀ s ∈ Icc 0 T, density k P u (position z v s) ≤ C * density k Q t (position z v s)) :
    distanceTo k P u z {position z v T} ≤ C * ∫ s in (0:ℝ)..T, speed k Q t z v s := by
  have hp := (position_continuousOn z hT hv).mono Ioc_subset_Icc_self
  have hρ : Measurable (density k P u) := by
    have hq : Measurable (fun x => P.eval x) := P.continuous.measurable
    unfold density
    fun_prop
  have hmeas : AEStronglyMeasurable (speed k P u z v) (volume.restrict (Ioc 0 T)) :=
    (hρ.comp_aemeasurable (hp.aemeasurable measurableSet_Ioc)).aestronglyMeasurable.mul
      hv.aestronglyMeasurable.norm
  have hle (s : ℝ) (hs : s ∈ Icc 0 T) :
      speed k P u z v s ≤ C * speed k Q t z v s := by
    unfold speed
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h _ hs) (norm_nonneg _)
  have hi : IntervalIntegrable (speed k P u z v) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    apply Integrable.mono' (hf.const_mul C).1 hmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ speed k P u z v s from
      mul_nonneg (density_nonneg _ _ _ _) (norm_nonneg _))]
    exact hle s (Ioc_subset_Icc_self hs)
  have hcost := subarc_cost hv hi le_rfl hT le_rfl
  rw [position_zero] at hcost
  rw [← intervalIntegral.integral_const_mul]
  exact (distanceTo_le k P u hcost).trans
    (intervalIntegral.integral_mono_on hT hi (hf.const_mul C) hle)

/-- Comparing densities on a small metric ball gives a comparison for
all strictly closer endpoints. The comparison curve need not be minimizing. -/
theorem switch_metric_compare (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hC : 1 ≤ C)
    (h : ∀ y, distanceTo k Q t z {y} < ε → density k P u y ≤ C * density k Q t y)
    (hw : distanceTo k Q t z {w} < ε) :
    distanceTo k P u z {w} ≤ C * distanceTo k Q t z {w} := by
  have hc := zero_lt_one.trans_le hC
  by_contra! hbad
  have hl := lt_min hw ((lt_div_iff₀' hc).mpr hbad)
  obtain ⟨a,ha,ha'⟩ := exists_lt_of_csInf_lt (pathCosts_nonempty hk hd hm t z w) hl
  obtain ⟨T,v,hT,hv,hfin,hf,he⟩ := ha
  have hfinish : position z v T = w := mem_singleton_iff.mp hfin
  change IntervalIntegrable (speed k Q t z v) volume 0 T at hf
  have hle := switch_cost (u := u) (C := C) hT hv hf (fun s hs => h _
    (((distanceTo_prefix hv hf hs).trans_eq he.symm).trans_lt (lt_min_iff.mp ha').1))
  rw [hfinish] at hle
  exact ((lt_div_iff₀' hc).mp (lt_min_iff.mp ha').2).not_ge
    (hle.trans_eq (congrArg (fun a => C*a) he.symm))

theorem switch_metric_near (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hC : 1 ≤ C)
    (h : ∀ᶠ y in 𝓝 z, density k P u y ≤ C * density k Q t y) :
    ∀ᶠ w in 𝓝 z, distanceTo k P u z {w} ≤ C * distanceTo k Q t z {w} := by
  have hQ : Q ≠ 0 := by intro h; simp [h] at hd
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨δ,hδ,hexit⟩ := positive_exit_cost k hQ t z hr
  filter_upwards [(distanceTo_tendsto_zero hk hQ t z (hm z)).eventually
    (gt_mem_nhds hδ)] with w hw
  refine switch_metric_compare hk hd hm hC (fun y hy => hr' ?_) hw
  rw [dist_eq_norm]
  exact lt_of_not_ge fun h' => hy.not_ge
    (le_csInf (pathCosts_nonempty hk hd hm t z y) (hexit _ h'))

end HeunSpectralTrees.Geometry
