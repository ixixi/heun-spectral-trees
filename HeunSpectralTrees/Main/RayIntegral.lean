module

public import HeunSpectralTrees.Main.RayDifferential
public import HeunSpectralTrees.Geometry.TerminalDirection
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Absolutely convergent Cauchy integrals of shortest rays -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Polynomial Filter Topology MeasureTheory Set

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {γ : ℝ → ℂ}

def rayField (γ : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ s in Ioi (0:ℝ), 1/(z-γ s)

theorem exponential_ratio (z : ℂ) (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    Tendsto (fun s => (Real.exp s:ℂ)/(z-γ s)) atTop (𝓝 (-terminalCoefficient γ)⁻¹) := by
  obtain ⟨hb,ht,_⟩ := hγ.terminal_limit hk hd hQ hm
  have h₀ : Tendsto (fun s => z/(Real.exp s:ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero,mul_zero,Function.comp_def,Real.exp_neg,
      Complex.ofReal_inv,div_eq_mul_inv] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero).const_mul z
  have h := h₀.sub ht
  rw [zero_sub] at h
  exact (h.inv₀ (neg_ne_zero.mpr hb)).congr (by
    intro s
    simp only [← sub_div,inv_div])

theorem pole_integrable_at_top (z : ℂ) (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    IntegrableAtFilter (fun s => 1/(z-γ s)) atTop volume := by
  let b := ‖(-terminalCoefficient γ)⁻¹‖+1
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((exponential_ratio z hγ hk hd hQ hm).norm.eventually (ge_mem_nhds (lt_add_one _)))
  have hc : Continuous γ := hγ.2.1
  refine ⟨Ioi R,Ioi_mem_atTop R,Integrable.mono' ((integrableOn_exp_neg_Ioi R).mul_const b)
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have h : ‖(Real.exp s:ℂ) / (z-γ s)‖ ≤ b := hR s hs.le
  simp only [Real.exp_neg,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos s),
    norm_one,inv_mul_eq_div] at h ⊢
  rw [le_div_iff₀ (Real.exp_pos _),div_mul_eq_mul_div,one_mul]
  exact h

theorem pole_integrable_at_tip (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) :
    IntegrableAtFilter (fun s => 1/(t-γ s)) (𝓝[>] 0) volume := by
  obtain ⟨a,ha,_,ht⟩ := hγ.departure_coefficient hk hd hQ hm hq
  let b := ‖a⁻¹‖+1
  let α : ℝ := (k:ℝ)/(k+1:ℝ)
  have hα : -1 < -α := neg_lt_neg (div_lt_one (by positivity) |>.mpr (lt_add_one _))
  obtain ⟨R,hR,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((ht.inv₀ ha).norm.eventually (ge_mem_nhds (lt_add_one _)))
  have hc : Continuous γ := hγ.2.1
  refine ⟨Ioo 0 R,Ioo_mem_nhdsGT hR,Integrable.mono'
    (((intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr hα).mul_const b)
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hl : ‖((γ s-t)/(departureScale k s:ℂ))⁻¹‖ ≤ b := h hs
  rw [inv_div,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (departureScale_pos k hs.1),norm_sub_rev] at hl
  rw [norm_div,norm_one,Real.rpow_neg hs.1.le,inv_mul_eq_div,
    le_div_iff₀ (Real.rpow_pos_of_pos hs.1 α),div_mul_eq_mul_div,one_mul]
  exact hl

theorem rayField_integrable (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hz : ∀ s : ℝ, 0 < s → z ≠ γ s) :
    IntegrableOn (fun s => 1/(z-γ s)) (Ioi (0:ℝ)) := by
  have hc : Continuous γ := hγ.2.1
  have hl : ContinuousOn (fun s => 1/(z-γ s)) (Ioi (0:ℝ)) :=
    continuousOn_const.div (continuous_const.sub hc).continuousOn
      (fun s hs => sub_ne_zero.mpr (hz s hs))
  refine integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mpr
    ⟨pole_integrable_at_top z hγ hk hd hQ hm,?_,hl.locallyIntegrableOn measurableSet_Ioi⟩
  by_cases h : z = t
  · subst z; exact pole_integrable_at_tip hγ hk hd hQ hm hq
  have hh : ContinuousOn (fun s => 1/(z-γ s)) (Icc (0:ℝ) 1) := by
    apply continuousOn_const.div (continuous_const.sub hc).continuousOn
    intro s hs
    change z - γ s ≠ 0
    rcases hs.1.eq_or_lt with he|he
    · rw [← he,hγ.1 0 le_rfl]
      exact sub_ne_zero.mpr h
    exact sub_ne_zero.mpr (hz s he)
  exact ⟨Icc 0 1,Icc_mem_nhdsGT zero_lt_one,hh.integrableOn_compact isCompact_Icc⟩

end HeunSpectralTrees.Energy
