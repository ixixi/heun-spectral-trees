module

public import HeunSpectralTrees.Periods.UnitJump
public import HeunSpectralTrees.Periods.Potential
import Mathlib.Tactic.Ring

/-! # Holomorphic action branches on the two sides of an ordinary edge -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Complex MeasureTheory Filter Selection Set
open scoped Topology

variable {μ : ProbabilityMeasure ℂ} {z : ℂ} {c : ℝ} {A B : ℂ → ℂ}

theorem potential_branch (hs : IsCompact (μ : Measure ℂ).support)
    (hz : z ∉ (μ : Measure ℂ).support) (ha : AnalyticAt ℂ A z)
    (he : logKernel μ =ᶠ[𝓝 z] fun x => -(A x).re-c) :
    cauchy μ z = -deriv A z := by
  have h : HasFDerivAt (fun w => -(A w).re) (realPartProduct (-deriv A z)) z := by
    have hd := Complex.reCLM.hasFDerivAt.comp z
      ha.differentiableAt.hasDerivAt.neg.complexToReal_fderiv
    exact hd
  have hv : realPartProduct (cauchy μ z) = realPartProduct (-deriv A z) :=
    (potential_derivative hs hz).unique ((h.sub_const c).congr_of_eventuallyEq he)
  apply Complex.ext
  · have hr : (cauchy μ z * 1).re = (-deriv A z * 1).re := DFunLike.congr_fun hv (1:ℂ)
    simpa using hr
  · have hi : (cauchy μ z * I).re = (-deriv A z * I).re := DFunLike.congr_fun hv I
    simpa using congrArg Neg.neg hi

theorem winning_branch (hs : IsCompact (μ : Measure ℂ).support)
    (hz : z ∉ (μ : Measure ℂ).support) (ha : AnalyticAt ℂ A z)
    (hb : AnalyticAt ℂ B z) (hle : (A z).re < (B z).re)
    (he : logKernel μ =ᶠ[𝓝 z] fun x => max (-(A x).re) (-(B x).re)-c) :
    cauchy μ z = -deriv A z := by
  have hl : ∀ᶠ x in 𝓝 z, (A x).re < (B x).re :=
    (continuous_re.continuousAt.comp ha.continuousAt).eventually_lt
      (continuous_re.continuousAt.comp hb.continuousAt) hle
  apply potential_branch (c := c) hs hz ha
  filter_upwards [he,hl] with x hx hx'
  rw [hx,max_eq_left (neg_le_neg hx'.le)]

def actionChart (A B : ℂ → ℂ) (t z : ℂ) := (A z-B z)-(A t-B t)

theorem chart_derivative {w : ℂ → ℂ} {t : ℂ}
    (ha : AnalyticAt ℂ A (w z)) (hb : AnalyticAt ℂ B (w z)) (hw : AnalyticAt ℂ w z)
    (he : (actionChart A B t ∘ w) =ᶠ[𝓝 z] id) :
    (deriv A (w z) - deriv B (w z)) * deriv w z = 1 := by
  have hd := ((ha.differentiableAt.hasDerivAt.fun_sub
    hb.differentiableAt.hasDerivAt).sub_const (A t-B t)).comp z hw.differentiableAt.hasDerivAt
  exact hd.unique ((hasDerivAt_id z).congr_of_eventuallyEq he)

theorem branches_jump {t : ℂ} {U : Set ℂ} {w : ℂ → ℂ}
    (hs : IsCompact (μ : Measure ℂ).support)
    (ht : (A t).re = (B t).re)
    (hu : IsOpen U) (hw : AnalyticOnNhd ℂ w U)
    (hi : LeftInvOn (actionChart A B t) w U)
    (ha : AnalyticOnNhd ℂ A (w '' U)) (hb : AnalyticOnNhd ℂ B (w '' U))
    (hno : ∀ x ∈ w '' U, (A x).re ≠ (B x).re → x ∉ (μ : Measure ℂ).support)
    (he : ∀ x ∈ w '' U, logKernel μ =ᶠ[𝓝 x] fun u => max (-(A u).re) (-(B u).re)-c)
    {q : ℂ → ℝ} (hc : HasCompactSupport q) (hq : ContDiff ℝ 1 q)
    (hsub : tsupport q ⊆ w '' U) :
    2*Real.pi * (∫ x, q x ∂(μ : Measure ℂ)) =
      ∫ y in {u : ℝ | ↑u*I ∈ U}, q (w (↑y*I)) := by
  have hF : AnalyticOnNhd ℂ (fun z => deriv w z * -deriv A (w z)) U :=
    fun z hz => (hw z hz).deriv.mul (((ha _ (mem_image_of_mem _ hz)).deriv.comp (hw z hz)).neg)
  have hf : ContinuousOn (actionChart A B t) (w '' U) :=
    (ha.continuousOn.sub hb.continuousOn).sub continuousOn_const
  have hreal (z : ℂ) (hz : z ∈ U) : (A (w z)).re - (B (w z)).re = z.re := by
    have h := congrArg Complex.re (hi hz)
    simpa only [actionChart,sub_re,ht,sub_self,sub_zero] using h
  refine unit_jump hu hw hf hi hs hF ?_ ?_ hc hq hsub
  · intro z hz hl
    have hv := mem_image_of_mem w hz
    have h₁ := sub_neg.mp ((hreal z hz).trans_lt hl)
    rw [pulledField,winning_branch hs (hno _ hv h₁.ne) (ha _ hv) (hb _ hv) h₁ (he _ hv)]
  · intro z hz hr
    have hv := mem_image_of_mem w hz
    have h₁ := sub_pos.mp (hr.trans_eq (hreal z hz).symm)
    have he' : logKernel μ =ᶠ[𝓝 (w z)] fun u => max (-(B u).re) (-(A u).re)-c := by
      filter_upwards [he _ hv] with x hx
      rw [hx,max_comm]
    have hd := chart_derivative (t := t) (ha _ hv) (hb _ hv) (hw _ hz)
      ((hu.eventually_mem hz).mono fun _ h => hi h)
    rw [pulledField,winning_branch hs (hno _ hv h₁.ne') (hb _ hv) (ha _ hv) h₁ he',← hd]
    ring

end HeunSpectralTrees.Periods
