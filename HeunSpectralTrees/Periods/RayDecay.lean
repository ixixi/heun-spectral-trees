module

public import HeunSpectralTrees.Geometry.Branch
public import HeunSpectralTrees.Selection.RankDecay
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Absolute integrability of the moving-endpoint Cauchy kernel -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set Real Geometry Selection
open scoped Topology

variable {k : ℕ} {t : ℂ} {Q : ℂ[X]} {γ : ℝ → ℂ}

theorem start_decay (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ IntegrableOn (fun s => 1/(γ s-t)) (Ioo 0 r) := by
  obtain ⟨a,ha,_,hc⟩ := hγ.departure_coefficient hk hd hQ hm ht
  have hp := norm_pos_iff.mpr ha
  obtain ⟨r,hr,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hc.norm.eventually (lt_mem_nhds (half_lt_self hp)))
  have he : -1 < -((k:ℝ)/(k+1:ℝ)) := by
    rw [neg_lt_neg_iff,div_lt_iff₀ (by positivity),one_mul]
    exact lt_add_one _
  have hi : IntegrableOn (fun s : ℝ => s^(-((k:ℝ)/(k+1:ℝ)))) (Ioo 0 r) := by
    have hx := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) he
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le |>.mp hx).mono_set Ioo_subset_Ioc_self
  refine ⟨r,hr,Integrable.mono' (hi.div_const (‖a‖/2))
    (by apply Measurable.aestronglyMeasurable; have := hγ.2.1.measurable; fun_prop) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hb' : ‖a‖/2 < ‖(γ s-t)/(departureScale k s:ℂ)‖ := hb hs
  have hv := departureScale_pos k hs.1
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv,lt_div_iff₀ hv] at hb'
  rw [norm_div,norm_one,Real.rpow_neg hs.1.le,← one_div,div_div]
  have hu := norm_pos_iff.mpr (sub_ne_zero.mpr (hγ.regular hk hd hm hs.1).1)
  unfold departureScale at hv hb'
  field_simp
  rw [mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ) < 2), ← div_mul_eq_mul_div]
  exact hb'.le

theorem ray_moment_at_tip_integrable (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0) :
    IntegrableOn (fun s => 1/(γ s-t)) (Ioi 0) := by
  obtain ⟨r,hr,hs⟩ := start_decay hγ hk hd hQ hm ht
  have h := (ray_exp_limit hγ hk hd hQ hm).sub
    (tendsto_exp_neg_atTop_nhds_zero.const_mul ‖t‖)
  rw [mul_zero,sub_zero] at h
  have hp := exp_pos (metricHeight k Q t)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (h.eventually (lt_mem_nhds (half_lt_self hp)))
  let R₀ := max r R
  have hmid : IntegrableOn (fun s => 1/(γ s-t)) (Icc r R₀) :=
    (continuousOn_const.div (hγ.2.1.continuousOn.sub continuousOn_const) fun s hx =>
      sub_ne_zero.mpr (hγ.regular hk hd hm (hr.trans_le hx.1)).1).integrableOn_compact isCompact_Icc
  have htail : IntegrableOn (fun s => 1/(γ s-t)) (Ioi (max r R)) := by
    apply Integrable.mono' ((integrableOn_exp_neg_Ioi (max r R)).div_const
      (exp (metricHeight k Q t)/2))
      (by apply Measurable.aestronglyMeasurable; have := hγ.2.1.measurable; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hx
    obtain ⟨hu,hv⟩ := max_lt_iff.mp hx
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (hγ.regular hk hd hm (hr.trans hu)).1)
    have h' := hR s hv.le
    rw [norm_div,norm_one,div_le_div_iff₀ hn (half_pos hp),one_mul,mul_comm]
    apply le_trans h'.le
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_norm_le _ _) (exp_pos _).le
  apply ((hs.union hmid).union htail).mono_set
  intro u hu
  rcases lt_or_ge u r with h₁|h₁
  · exact Or.inl (Or.inl ⟨hu,h₁⟩)
  rcases le_or_gt u R₀ with h₂|h₂
  · exact Or.inl (Or.inr ⟨h₁,h₂⟩)
  exact Or.inr h₂

end HeunSpectralTrees.Periods
