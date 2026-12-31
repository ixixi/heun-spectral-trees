module

public import HeunSpectralTrees.Geometry.PlaneMeeting
public import HeunSpectralTrees.Geometry.InnerProper
import Mathlib.Tactic.Linarith

/-! # Reflection principle for a minimizing inner ray -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric MeasureTheory
open scoped Topology ComplexConjugate

variable {k m : ℕ} {γ : ℝ → ℂ} {Q : Polynomial ℂ} {t : ℂ}

theorem inner_cost_reflection (k m : ℕ) (z w : ℂ) :
    pathCosts k (X^m) 1 z {w} ⊆ pathCosts k (X^m) 1 (conj z) {conj w} := by
  rintro r ⟨L,v,hL,hv,hm,hf,hr⟩
  have hv' : IntervalIntegrable (fun x => conj (v x)) volume 0 L := by
    rw [intervalIntegrable_iff] at hv ⊢
    exact RCLike.conjLIE.integrable_comp_iff.mpr hv
  have he (x : ℝ) :
      conj z + (∫ u in (0:ℝ)..x, conj (v u)) = conj (z + ∫ u in (0:ℝ)..x, v u) := by
    rw [intervalIntegral.intervalIntegral_conj,map_add]
  have hd (x : ℂ) : density k (X^m) 1 (conj x) = density k (X^m) 1 x := by
    rw [inner_density,inner_density,← map_one (conj : ℂ →+* ℂ),← map_sub,
      Complex.norm_conj,Complex.norm_conj,map_one]
  refine ⟨L,fun x => conj (v x),hL,hv',?_,?_,?_⟩
  · rw [he,mem_singleton_iff.mp hm]; exact rfl
  · simpa only [he,hd,Complex.norm_conj] using hf
  · simpa only [he,hd,Complex.norm_conj] using hr

theorem inner_reflection (hγ : IsGeodesicRay k (X^m) 1 γ) :
    IsGeodesicRay k (X^m) 1 (fun s => conj (γ s)) := by
  refine ⟨fun s hs => by simp only [hγ.1 _ hs,map_one],continuous_star.comp hγ.2.1,?_⟩
  intro r s hr hs
  rw [← hγ.2.2 r s hr hs]
  apply congrArg sInf
  have h := inner_cost_reflection k m (conj (γ r)) (conj (γ s))
  rw [starRingEnd_self_apply,starRingEnd_self_apply] at h
  exact h.antisymm (inner_cost_reflection k m _ _)

theorem IsGeodesicRay.escape (hγ : IsGeodesicRay k Q t γ) (hk : 0 < k)
    (hQ : Q ≠ 0) (hm : ∀ z, Q.rootMultiplicity z < k) :
    Tendsto (fun s => ‖γ s‖) atTop atTop := by
  let D := fun z => distanceTo k Q t t {z}
  have hc : Continuous D :=
    (plane_continuous_distanceTo hk hQ hm t).comp (continuous_const.prodMk continuous_id)
  apply Filter.tendsto_atTop.2
  intro r
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℂ) (max 0 r)).exists_isMaxOn
    ⟨0,mem_closedBall_self (le_max_left _ _)⟩ hc.continuousOn
  filter_upwards [eventually_gt_atTop (D z),eventually_ge_atTop 0] with s hs hs'
  by_contra! hlt
  have hh : D (γ s) ≤ D z := hz (mem_closedBall.mpr (by
    rw [dist_zero_right]; exact hlt.le.trans (le_max_right _ _)))
  exact hs.not_ge ((hγ.time hs').symm.trans_le hh)

theorem inner_real (hk : 0 < k) (hm : m < k) (hm' : 0 < m)
    (hγ : IsGeodesicRay k (X^m) 1 γ) (he : ∀ s, (γ s).im = 0) :
    ∀ s > (0:ℝ), 1 < (γ s).re := by
  have hr := fun s => Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (he s))
  have hQ : (X:Polynomial ℂ)^m ≠ 0 := pow_ne_zero _ X_ne_zero
  have hM := inner_multiplicity hm
  have hc : Continuous (fun u => (γ u).re) := Complex.continuous_re.comp hγ.2.1
  have hpos (s : ℝ) (hs : 0 < s) : 0 < (γ s).re := by
    by_contra! hh
    have hz : 0 < (γ 0).re := by rw [hγ.1 _ le_rfl,Complex.one_re]; exact zero_lt_one
    obtain ⟨r,hur,heq⟩ := intermediate_value_Icc' hs.le hc.continuousOn ⟨hh,hz.le⟩
    change (γ r).re = 0 at heq
    have hp := hur.1.lt_of_ne (fun h => hz.ne (by rw [h,heq]; exact h.symm))
    apply (hγ.regular hk hQ hM hp).2
    have hzero := hr r
    rw [heq,Complex.ofReal_zero] at hzero
    rw [hzero.symm,eval_pow,eval_X,zero_pow hm'.ne']
  intro s hs
  obtain ⟨u,hu,h₁⟩ := ((eventually_gt_atTop s).and
    ((hγ.escape hk hQ hM).eventually (eventually_gt_atTop 1))).exists
  change 1 < ‖γ u‖ at h₁
  have hh : 1 < (γ u).re := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hpos u (hs.trans hu))] using
      (show 1 < ‖((γ u).re:ℂ)‖ by rw [hr]; exact h₁)
  by_contra! hle
  obtain ⟨r,h₃,h₄⟩ := intermediate_value_Icc hu.le hc.continuousOn ⟨hle,hh.le⟩
  change (γ r).re = 1 at h₄
  apply (hγ.regular hk hQ hM (hs.trans_le h₃.1)).1
  exact (hr r).symm.trans (by rw [h₄,Complex.ofReal_one])

theorem inner_half_plane (hk : 0 < k) (hm : m < k) (hm' : 0 < m)
    (hγ : IsGeodesicRay k (X^m) 1 γ) :
    (∀ s > (0:ℝ), (γ s).im = 0 ∧ 1 < (γ s).re) ∨
    (∀ s > (0:ℝ), 0 < (γ s).im) ∨ (∀ s > (0:ℝ), (γ s).im < 0) := by
  by_cases hh : ∃ s > (0:ℝ), (γ s).im = 0
  · obtain ⟨s,hs,h⟩ := hh
    have hr := (inner_reflection hγ).eq_of_meeting hγ hk
      (pow_ne_zero _ X_ne_zero) (inner_multiplicity hm) hs hs (Complex.conj_eq_iff_im.mpr h)
    have he (t) := Complex.conj_eq_iff_im.mp (show conj (γ t) = γ t from congrFun hr t)
    exact Or.inl (fun t ht => ⟨he _,inner_real hk hm hm' hγ he t ht⟩)
  right
  push Not at hh
  by_cases h : ∀ s > (0:ℝ), 0 < (γ s).im
  · exact Or.inl h
  push Not at h
  obtain ⟨s,hs,hs'⟩ := h
  refine Or.inr ?_
  intro t ht
  by_contra! h₁
  obtain ⟨r,hr,hr'⟩ := isPreconnected_Ioi.intermediate_value hs ht
    (Complex.continuous_im.comp hγ.2.1).continuousOn ⟨hs',h₁⟩
  exact hh r hr hr'

end HeunSpectralTrees.Geometry
