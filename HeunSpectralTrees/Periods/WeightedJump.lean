module

public import HeunSpectralTrees.Periods.RightComplex
import Mathlib.Tactic.Ring

/-! # A variable holomorphic jump across the imaginary axis -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Complex MeasureTheory Filter Selection Set
open scoped Topology

variable {p q : ℂ → ℝ} {w L R : ℂ → ℂ} {U : Set ℂ} {μ : ProbabilityMeasure ℂ}

theorem mul_test {F : ℂ → ℂ} (hc : HasCompactSupport p) (hp : ContDiff ℝ 1 p)
    (ha : ∀ z ∈ tsupport p, AnalyticAt ℂ F z) :
    let g := fun x => F x * (p x:ℂ)
    HasCompactSupport g ∧ ContDiff ℝ 1 g ∧ ∀ x, barDiff g x 1 = F x * barTest p x := by
  let g := fun x => F x*(p x:ℂ)
  have hp' := contDiff_ofReal_test hp
  have h₀ : HasCompactSupport (fun x => (p x:ℂ)) := by
    rw [HasCompactSupport,tsupport_ofReal_test]
    exact hc
  have hout (z : ℂ) (hz : z ∉ tsupport p) : g =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [(isClosed_tsupport p).isOpen_compl.mem_nhds hz] with y hy
    have h : p y = 0 := by by_contra h; exact hy (subset_tsupport p h)
    simp only [g,h,ofReal_zero,mul_zero]
  refine ⟨HasCompactSupport.mul_left (f := F) h₀,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro z
    by_cases hz : z ∈ tsupport p
    · exact (((ha z hz).contDiffAt (n := 1)).restrict_scalars ℝ).mul hp'.contDiffAt
    exact contDiffAt_const.congr_of_eventuallyEq (hout z hz)
  intro z
  by_cases hz : z ∈ tsupport p
  · have h := (ha z hz).differentiableAt.restrictScalars ℝ
    rw [← barTest_ofReal hp]
    have he : barDiff g z 1 =
        F z * barDiff (fun x => (p x:ℂ)) z 1 + (p z:ℂ) * barDiff F z 1 := by
      simp only [g,barDiff,fderiv_fun_mul h (hp'.differentiable one_ne_zero z),
        add_apply,smul_apply,smul_eq_mul]
      ring
    rw [he,barDiff_vanish (ha z hz),mul_zero,add_zero]
  have h : barTest p z = 0 := by by_contra h; exact hz (barTest_support p h)
  change barDiff g z 1 = _
  rw [barDiff,(hout z hz).fderiv_eq,h]
  simp

theorem weighted_jump_test (hU : IsOpen U) (hw : AnalyticOnNhd ℂ w U) (hi : InjOn w U)
    (hμ : IsCompact (μ : Measure ℂ).support)
    (ha : AnalyticOnNhd ℂ L U) (hb : AnalyticOnNhd ℂ R U)
    (hL : ∀ z ∈ U, z.re < 0 → pulledField μ w z = L z)
    (hR : ∀ z ∈ U, 0 < z.re → pulledField μ w z = R z)
    (hc : HasCompactSupport q) (hq : ContDiff ℝ 1 q) (hs : tsupport q ⊆ w '' U)
    (hpc : HasCompactSupport p) (hpd : ContDiff ℝ 1 p)
    (hp : tsupport p ⊆ U) (he : EqOn p (q ∘ w) U) :
    ((2*Real.pi * (∫ x, q x ∂(μ : Measure ℂ)) : ℝ) : ℂ) =
      ∫ y : ℝ, (R (↑y*I)-L (↑y*I)) * (p (↑y*I):ℂ) := by
  have h := pull_barTest hU hw hi hμ hc hq hs hp he
  let D := fun z => R z-L z
  have hd (z : ℂ) (hz : z ∈ tsupport p) : AnalyticAt ℂ D z :=
    (hb z (hp hz)).sub (ha z (hp hz))
  obtain ⟨h₀,h₁,h₂⟩ := mul_test hpc hpd hd
  have h₃ := right_barDiff h₀ h₁
  simp_rw [h₂] at h₃
  have hx : (fun z => pulledField μ w z * barTest p z) =ᵐ[volume]
      fun z => L z * barTest p z + {u : ℂ | 0 < u.re}.indicator (fun u => D u * barTest p u) z := by
    filter_upwards [ae_off_imaginary_axis] with z hz
    by_cases hu : z ∈ U
    · rcases hz.lt_or_gt with h₄|h₄
      · rw [hL z hu h₄,indicator_of_notMem (show z ∉ {u : ℂ | 0 < u.re} from not_lt.mpr h₄.le),add_zero]
      · rw [hR z hu h₄,indicator_of_mem (show z ∈ {u : ℂ | 0 < u.re} from h₄)]
        unfold D
        ring
    · have h₄ : barTest p z = 0 := by by_contra hx; exact hu (hp (barTest_support p hx))
      simp [h₄,indicator]
  obtain ⟨i₁,h₄⟩ := analytic_barTest hpc hpd (fun z hz => ha z (hp hz))
  have i₂ := (analytic_barTest hpc hpd hd).1.indicator (s := {z : ℂ | 0 < z.re}) (measurableSet_lt measurable_const measurable_re)
  rw [integral_congr_ae hx,integral_add i₁ i₂,h₄,zero_add,h₃,neg_inj] at h
  exact h.symm

end HeunSpectralTrees.Periods
