module

public import HeunSpectralTrees.Main.RayEquation
public import Mathlib.Analysis.Calculus.DSlope
public import HeunSpectralTrees.Geometry.Meeting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A uniformly bounded inverse secant ratio based at a regular point of a ray -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Complex

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ : ℝ → ℂ} {a : ℝ}

def secantRatio (γ : ℝ → ℂ) (a u : ℝ) : ℂ :=
  deriv γ a / dslope γ a u

theorem secant_product (γ : ℝ → ℂ) (a u : ℝ) :
    (u-a:ℝ) * dslope γ a u = γ u - γ a := by
  rcases eq_or_ne u a with h | h
  · simp [h]
  rw [dslope_of_ne γ h,slope_def_module,real_smul,ofReal_inv]
  exact mul_inv_cancel_left₀ (ofReal_ne_zero.mpr (sub_ne_zero.mpr h)) _

theorem secant_regular (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ha : 0 < a) :
    Continuous (dslope γ a) ∧ ∀ u : ℝ, 0 ≤ u → dslope γ a u ≠ 0 := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro u
    rcases eq_or_ne u a with h | h
    · subst u
      exact continuousAt_dslope_same.mpr (hγ.differentiableAt hk hd hm ha)
    exact (continuousAt_dslope_of_ne h).mpr hγ.2.1.continuousAt
  intro u hu
  rcases eq_or_ne u a with h | h
  · rw [h,dslope_same]
    exact hγ.velocity_ne_zero hk hd hQ hm ha
  have hx : γ u - γ a ≠ 0 := sub_ne_zero.mpr fun he => h (hγ.same_time hγ hu ha.le he)
  rw [← secant_product] at hx
  exact right_ne_zero_of_mul hx

theorem secant_decay (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ha : 0 < a) :
    Tendsto (secantRatio γ a) atTop (𝓝 0) := by
  obtain ⟨hb,h,h'⟩ := hγ.terminal_limit hk hd hQ hm
  have ht : Tendsto (fun u : ℝ => (u-a)*Real.exp (-u)) atTop (𝓝 0) := by
    simpa only [pow_one,sub_mul,sub_zero,mul_zero,Pi.sub_apply] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).sub
        (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul a)
  have hu := (h.sub ((continuous_ofReal.continuousAt.tendsto.comp
    Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (γ a)))
  simp only [ofReal_zero,mul_zero,sub_zero] at hu
  have he := ((continuous_ofReal.continuousAt.tendsto.comp ht).const_mul (deriv γ a)).div hu hb
  simp only [ofReal_zero,mul_zero,zero_div] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop a] with u hu
  simp only [Pi.div_apply,Function.comp_apply,Real.exp_neg,ofReal_mul,ofReal_inv]
  have hv : (Real.exp u : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos u).ne'
  have hd' := (secant_regular hγ hk hd hQ hm ha).2 u (ha.trans hu).le
  have hn := ofReal_ne_zero.mpr (sub_ne_zero.mpr hu.ne')
  rw [show γ u / (Real.exp u:ℂ) - γ a*(Real.exp u:ℂ)⁻¹ =
    (γ u - γ a) / (Real.exp u:ℂ) by rw [sub_div,div_eq_mul_inv (γ a)],← secant_product,secantRatio]
  field_simp

theorem secant_bound (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → ‖secantRatio γ a u‖ ≤ C := by
  obtain ⟨hg,hn⟩ := secant_regular hγ hk hd hQ hm ha
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((secant_decay hγ hk hd hQ hm ha).norm.eventually
    (ge_mem_nhds (show ‖(0:ℂ)‖ < 1 by simp)))
  have hc : ContinuousOn (secantRatio γ a) (Icc 0 b) :=
    continuousOn_const.div hg.continuousOn (fun u hu => hn _ hu.1)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max 1 C,le_max_left ..,fun u hu => ?_⟩
  rcases le_total b u with h|h
  · exact (hb u h).trans (le_max_left ..)
  exact (hC u ⟨hu,h⟩).trans (le_max_right ..)

end HeunSpectralTrees.Energy
