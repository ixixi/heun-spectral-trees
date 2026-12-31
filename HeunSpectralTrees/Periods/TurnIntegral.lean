module

public import HeunSpectralTrees.Periods.OpenSector
public import HeunSpectralTrees.Geometry.Ratio
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # Angular integrals on a compact segment of a ray -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Set Geometry Complex MeasureTheory Metric
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {t w : ℂ} {γ : ℝ → ℂ} {A : ℝ → ℝ} {x y : ℝ}

def turnIntegral (γ : ℝ → ℂ) (x y : ℝ) (w : ℂ) :=
  ∫ u in Icc x y, (deriv γ u / (γ u-w)).im

theorem angle_derivative (hc : ContinuousOn A (Ici 0))
    (hf : ∀ u ∈ Ici 0, unitDirection (γ u-w) = phase (A u))
    (hw : w ∉ range γ) (hx : 0 < x) (hd : DifferentiableAt ℝ γ x) :
    HasDerivAt A (deriv γ x / (γ x-w)).im x := by
  have hn (z : ℝ) := sub_ne_zero.mpr (show γ z ≠ w from fun h ↦ hw ⟨z,h⟩)
  let f := fun u ↦ (γ u-w)/(γ x-w)
  have hfx : f x = 1 := div_self (hn _)
  have hc' : ContinuousAt A x := (hc x hx.le).continuousAt (Ici_mem_nhds hx)
  have hf' : HasDerivAt f (deriv γ x/(γ x-w)) x :=
    (hd.hasDerivAt.sub_const w).div_const _
  have hlog := hf'.clog_real (by rw [hfx]; exact one_mem_slitPlane)
  rw [hfx,div_one] at hlog
  have hl : HasDerivAt (fun u ↦ (f u).arg) (deriv γ x/(γ x-w)).im x :=
    by simpa only [Function.comp_def,imCLM_apply,log_im] using
      imCLM.hasFDerivAt.comp_hasDerivAt x hlog
  apply (hl.add_const (A x)).congr_of_eventuallyEq
  have hh := hc'.sub (continuousAt_const (y := A x))
  have hb : ∀ᶠ u in 𝓝 x, |A u-A x| < π := hh.abs.eventually
    (gt_mem_nhds (by simp [Real.pi_pos]))
  filter_upwards [hb,Ici_mem_nhds hx] with u hu hu'
  have harg : phase (A u-A x) = unitDirection (f u) := by
    rw [phase_sub,div_eq_iff (phase_ne _),← hf _ hu',← hf _ hx.le,
      ← unitDirection_mul,show f u * (γ x-w) = γ u-w from div_mul_cancel₀ _ (hn x)]
  have he : (f u).arg = A u - A x := by
    have h := Circle.arg_exp (abs_lt.mp hu).1 (abs_lt.mp hu).2.le
    change (phase (A u-A x)).arg = _ at h
    rw [harg,unitDirection,div_eq_mul_inv,mul_comm,← ofReal_inv,Complex.arg_real_mul _ (inv_pos.mpr (norm_pos_iff.mpr
      (show f u ≠ 0 from div_ne_zero (hn _) (hn _))))] at h
    exact h
  exact (sub_add_cancel (A u) (A x)).symm.trans (congrArg (·+A x) he.symm)

theorem turnIntegral_eq (hγ : IsShortestRay k Q t γ) (hk : 0 < k)
    (hd : Q.natDegree = k+1) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hc : ContinuousOn A (Ici 0))
    (hf : ∀ u ∈ Ici 0, unitDirection (γ u-w) = phase (A u))
    (hw : w ∉ range γ) (hx : 0 < x) (hxy : x ≤ y) :
    turnIntegral γ x y w = A y - A x := by
  have hi : ContinuousOn (fun u ↦ (deriv γ u / (γ u-w)).im) (Icc x y) := by
    refine continuous_im.comp_continuousOn (ContinuousOn.div ?_
      (hγ.2.1.continuousOn.sub continuousOn_const) ?_)
    · exact fun _ h ↦ (hγ.acceleration hk hd hm (hx.trans_le h.1)).continuousAt.continuousWithinAt
    · exact fun u _ ↦ sub_ne_zero.mpr (fun h ↦ hw ⟨u,h⟩)
  rw [turnIntegral,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hxy]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hi.intervalIntegrable_of_Icc hxy)
  rw [uIcc_of_le hxy]
  exact fun _ h ↦ angle_derivative hc hf hw (hx.trans_le h.1)
    (hγ.differentiableAt hk hd hm (hx.trans_le h.1))

end HeunSpectralTrees.Periods
