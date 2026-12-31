module

public import HeunSpectralTrees.Periods.NormalCoordinate
public import HeunSpectralTrees.Periods.TestMeasure
import Mathlib.Tactic.Ring

/-! # The measure on a transverse two-branch edge -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Complex MeasureTheory Filter Selection Set Metric
open scoped Topology

variable {μ : ProbabilityMeasure ℂ} {t : ℂ} {c : ℝ} {A B : ℂ → ℂ}

def edgeCurve (w : ℂ → ℂ) (u : ℝ) := w (↑u*I)

theorem imaginary_mem_ball {r u : ℝ} (hu : u ∈ Ioo (-r) r) : (u:ℂ)*I ∈ ball (0:ℂ) r := by
  rw [mem_ball,dist_zero_right,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_lt]
  exact hu

theorem jump_measure (hs : IsCompact (μ : Measure ℂ).support)
    (ht : (A t).re = (B t).re)
    (ha : AnalyticAt ℂ A t) (hb : AnalyticAt ℂ B t)
    (hn : deriv A t ≠ deriv B t)
    (hno : ∀ᶠ x in 𝓝 t, (A x).re ≠ (B x).re → x ∉ (μ : Measure ℂ).support)
    (he : logKernel μ =ᶠ[𝓝 t] fun u => max (-(A u).re) (-(B u).re)-c) :
    ∃ (w : ℂ → ℂ) (r d : ℝ), 0 < r ∧ 0 < d ∧ w 0 = t ∧
      AnalyticOnNhd ℂ w (ball 0 r) ∧ LeftInvOn (actionChart A B t) w (ball 0 r) ∧
      (∀ u ∈ Ioo (-r) r, (A (edgeCurve w u)-B (edgeCurve w u)).re = 0 ∧
        (A (edgeCurve w u)-B (edgeCurve w u)).im = (A t-B t).im + u ∧
        (deriv A (edgeCurve w u) - deriv B (edgeCurve w u)) * deriv (edgeCurve w) u = I ∧
        ‖deriv A (edgeCurve w u) - deriv B (edgeCurve w u)‖ * ‖deriv (edgeCurve w) u‖ = 1) ∧
      (ENNReal.ofReal (2*Real.pi) • (μ : Measure ℂ)).restrict (ball t d) =
        ((volume.restrict (Ioo (-r) r)).map (edgeCurve w)).restrict (ball t d) := by
  obtain ⟨w,r,hr,h₀,hw,hi,hb',hd,hq⟩ := normal_coordinate hs ht ha hb hn hno he
  obtain ⟨d,hd',hv⟩ := nhds_basis_closedBall.mem_iff.mp hb'
  refine ⟨w,r,d,hr,hd',h₀,hw,hi,?_,?_⟩
  · intro u hu
    have hu' := imaginary_mem_ball hu
    have h₁ := hi hu'
    have h₂ := hd _ hu'
    have hc : HasDerivAt (fun x : ℝ => (x:ℂ)*I) I u := by
      simpa using (hasDerivAt_id' u).ofReal_comp.mul_const I
    have h₃ : HasDerivAt (edgeCurve w) (deriv w (↑u*I)*I) u :=
      (hw _ hu').differentiableAt.hasDerivAt.comp u hc
    have h₄ : (deriv A (edgeCurve w u) - deriv B (edgeCurve w u)) * deriv (edgeCurve w) u = I := by
      rw [h₃.deriv,edgeCurve,← mul_assoc,h₂,one_mul]
    refine ⟨?_,?_,h₄,by rw [← norm_mul,h₄,norm_I]⟩
    · simpa [edgeCurve,actionChart,ht] using congrArg Complex.re h₁
    · have h₅ : A (edgeCurve w u) - B (edgeCurve w u) = (u:ℂ)*I + (A t-B t) :=
        sub_eq_iff_eq_add.mp h₁
      rw [h₅,add_im,mul_im,ofReal_re,ofReal_im,I_re,I_im]
      ring
  · have hc : ContinuousOn (edgeCurve w) (Ioo (-r) r) :=
      hw.continuousOn.comp (f := fun x : ℝ => (x:ℂ)*I)
        (by fun_prop) (fun _ h => imaginary_mem_ball h)
    have hk : closure (ball t d) ⊆ closedBall t d := closure_minimal ball_subset_closedBall isClosed_closedBall
    have : IsFiniteMeasure (ENNReal.ofReal (2*Real.pi) • (μ : Measure ℂ)) :=
      ⟨by rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]; exact ENNReal.ofReal_lt_top⟩
    apply measure_eq_of_tests isOpen_ball
      ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hk) (hk.trans hv)
    intro p hp hp' hsub
    rw [integral_smul_measure,integral_map (hc.aemeasurable measurableSet_Ioo)
      hp'.continuous.aestronglyMeasurable,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
    exact hq p hp hp' hsub

end HeunSpectralTrees.Periods
