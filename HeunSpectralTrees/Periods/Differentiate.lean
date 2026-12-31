module

public import HeunSpectralTrees.Periods.Transport
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Every transported parameter derivative is the integral of the corresponding density
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open MeasureTheory Filter Metric Set
open scoped Topology

variable {R : ℝ} {t s : ℂ} {U B : ℝ → ℂ}

theorem transportTerm_integrable (a : ℂ) (n : ℕ) (hR : 0 < R)
    (hU : ContinuousOn U (Ioo 0 1)) (hb : ∀ x ∈ Ioo (0 : ℝ) 1, ‖U x‖ ≤ R)
    (hB : Integrable B pathMeasure) (hs : s ∈ closedBall t (1/(2*R))) :
    Integrable (transportTerm a n t U B s) pathMeasure := by
  obtain ⟨L, hi, hL⟩ := transportTerm_bound a t n hR hb hB
  exact hi.mono' (transportTerm_measurable a n hR hU hb hB hs)
    (hL.mono fun _ hx => hx s hs)

theorem transportTerm_integral_derivative (a : ℂ) (n : ℕ) (hR : 0 < R)
    (hU : ContinuousOn U (Ioo 0 1)) (hb : ∀ x ∈ Ioo (0 : ℝ) 1, ‖U x‖ ≤ R)
    (hB : Integrable B pathMeasure) (hs : s ∈ ball t (1/(2*R))) :
    HasDerivAt (fun v => ∫ x, transportTerm a n t U B v x ∂pathMeasure)
      (∫ x, transportTerm a (n+1) t U B s x ∂pathMeasure) s := by
  obtain ⟨L, hi, hL⟩ := transportTerm_bound a t (n+1) hR hb hB
  have hs' : closedBall t (1/(2*R)) ∈ 𝓝 s :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hs) ball_subset_closedBall
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := transportTerm a n t U B) (F' := transportTerm a (n+1) t U B)
    hs' ?_ (transportTerm_integrable a n hR hU hb hB (ball_subset_closedBall hs))
    (transportTerm_measurable a (n+1) hR hU hb hB (ball_subset_closedBall hs)) hL hi ?_).2
  · filter_upwards [hs'] with v hv
    exact transportTerm_measurable a n hR hU hb hB hv
  · filter_upwards [show Ioo (0 : ℝ) 1 ∈ ae pathMeasure from ae_restrict_mem measurableSet_Ioo]
      with x hx
    intro v hv
    exact (transportFactor_derivative a n (transport_slit hR hv (hb x hx))).mul_const (B x)

theorem transport_analytic (a t : ℂ) (hR : 0 < R)
    (hU : ContinuousOn U (Ioo 0 1)) (hb : ∀ x ∈ Ioo (0 : ℝ) 1, ‖U x‖ ≤ R)
    (hB : Integrable B pathMeasure) :
    AnalyticAt ℂ (transportIntegral a t U B) t := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [ball_mem_nhds t (by positivity : 0 < 1/(2*R))] with s hs
  exact (transportTerm_integral_derivative a 0 hR hU hb hB hs).differentiableAt

theorem transport_jet (a : ℂ) (n : ℕ) (hR : 0 < R)
    (hU : ContinuousOn U (Ioo 0 1)) (hb : ∀ x ∈ Ioo (0 : ℝ) 1, ‖U x‖ ≤ R)
    (hB : Integrable B pathMeasure) (hs : s ∈ ball t (1/(2*R))) :
    iteratedDeriv n (transportIntegral a t U B) s =
      ∫ x, transportTerm a n t U B s x ∂pathMeasure := by
  induction n generalizing s with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    have he : iteratedDeriv n (transportIntegral a t U B) =ᶠ[𝓝 s]
        (fun v => ∫ x, transportTerm a n t U B v x ∂pathMeasure) := by
      filter_upwards [isOpen_ball.mem_nhds hs] with v hv
      exact ih hv
    rw [iteratedDeriv_succ, he.deriv_eq,
      (transportTerm_integral_derivative a n hR hU hb hB hs).deriv]

theorem transport_derivative_at_center (a t : ℂ) (n : ℕ) (hR : 0 < R)
    (hU : ContinuousOn U (Ioo 0 1)) (hb : ∀ x ∈ Ioo (0 : ℝ) 1, ‖U x‖ ≤ R)
    (hB : Integrable B pathMeasure) :
    iteratedDeriv n (transportIntegral a t U B) t =
      ∫ x, rising a n * U x^n * B x ∂pathMeasure := by
  rw [transport_jet a n hR hU hb hB (mem_ball_self (by positivity))]
  simp only [transportTerm, transportFactor, sub_self, zero_mul, sub_zero,
    Complex.one_cpow, mul_one]

end HeunSpectralTrees.Periods
