module

public import HeunSpectralTrees.Periods.PathOperator
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Tactic.Ring

/-!
# Exact differentials along ordinary arcs of the cover

Only continuity of the chosen lift is needed. At each interior point,
a local inverse of the power function supplies a holomorphic chart.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {z y : ℝ → ℂ} {x : ℝ}

def pathDensity (t : ℂ) (z y : ℝ → ℂ) (x : ℝ) := y x / (z x - t) * deriv z x

def pathBracket (k : ℕ) (Q : ℂ[X]) (t : ℂ) (z y : ℝ → ℂ) (x : ℝ) :=
  Q.eval (z x) * y x / (z x - t)^k

theorem ordinary_chart (hk : 2 ≤ k)
    (hz : ContinuousAt z x) (hy : ContinuousAt y x) (hn : z x - t ≠ 0)
    (hc : ∀ᶠ s in 𝓝 x, Q.eval (z s) * y s ^ k = z s - t) :
    ∃ Y : ℂ → ℂ → ℂ,
      (∀ᶠ s in 𝓝 t, DifferentiableAt ℂ (Y (z x)) s) ∧
      (∀ᶠ s in 𝓝 t, Q.eval (z x) * Y (z x) s ^ k = z x - s) ∧
      DifferentiableAt ℂ (fun u => Y u t) (z x) ∧
      (∀ᶠ u in 𝓝 (z x), Q.eval u * Y u t ^ k = u - t) ∧
      (∀ᶠ s in 𝓝 x, Y (z s) t = y s) := by
  have he := hc.self_of_nhds
  have hn' : Q.eval (z x) * y x ^ k ≠ 0 := ne_of_eq_of_ne he hn
  have hQ := left_ne_zero_of_mul hn'
  have hv : y x ≠ 0 := by
    intro h
    exact (right_ne_zero_of_mul hn') (by rw [h, zero_pow (by omega : k ≠ 0)])
  let f := fun u : ℂ => u ^ k
  have ha : AnalyticAt ℂ f (y x) := analyticAt_id.pow k
  have hd : deriv f (y x) ≠ 0 := by
    rw [show deriv f (y x) = (k : ℂ) * y x ^ (k - 1) from (hasDerivAt_pow k (y x)).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hv)
  let g := ha.hasStrictDerivAt.localInverse _ _ _ hd
  have hg : AnalyticAt ℂ g (f (y x)) := ha.analyticAt_localInverse hd
  have hr : ∀ᶠ u in 𝓝 (f (y x)), (g u) ^ k = u :=
    ha.hasStrictDerivAt.eventually_right_inverse hd
  have hl : ∀ᶠ u in 𝓝 (y x), g (u ^ k) = u := ha.hasStrictDerivAt.eventually_left_inverse hd
  have hh : (z x - t)/Q.eval (z x) = f (y x) := by
    rw [← he, mul_div_cancel_left₀ _ hQ]
  rw [← hh] at hg hr
  let Y := fun u s : ℂ => g ((u-s) / Q.eval u)
  have h₁ : AnalyticAt ℂ (fun s => (z x-s)/Q.eval (z x)) t :=
    (analyticAt_const.sub analyticAt_id).div analyticAt_const hQ
  have h₂ : AnalyticAt ℂ (fun u => (u-t)/Q.eval u) (z x) :=
    (analyticAt_id.sub analyticAt_const).div (analyticAt_id.aeval_polynomial Q) hQ
  refine ⟨Y, ?_, ?_, (hg.comp (f := fun u => (u-t)/Q.eval u) (x := z x) h₂).differentiableAt, ?_, ?_⟩
  · exact (hg.comp (f := fun s => (z x-s)/Q.eval (z x)) (x := t) h₁).eventually_analyticAt.mono fun _ h => h.differentiableAt
  · filter_upwards [h₁.continuousAt.eventually hr] with s hs
    unfold Y
    rw [hs, mul_div_cancel₀ _ hQ]
  · filter_upwards [h₂.continuousAt.eventually hr,
      (Q.hasDerivAt _).continuousAt.eventually_ne hQ] with u hu hu'
    unfold Y
    rw [hu, mul_div_cancel₀ _ hu']
  · filter_upwards [hy.eventually hl, hc,
      hz.eventually ((Q.hasDerivAt _).continuousAt.eventually_ne hQ)] with s hs hs' hn''
    unfold Y
    rw [← hs', mul_div_cancel_left₀ _ hn'', hs]

theorem bracket_derivative (hk : 2 ≤ k) (hQ : Q.natDegree ≤ k + 1)
    (hz : DifferentiableAt ℝ z x) (hy : ContinuousAt y x) (hn : z x - t ≠ 0)
    (hc : ∀ᶠ s in 𝓝 x, Q.eval (z s) * y s ^ k = z s - t) :
    HasDerivAt (pathBracket k Q t z y)
      (-alpha k * pathOperator k Q t (z x) (pathDensity t z y x)) x := by
  obtain ⟨Y, ht, he, hd, hu, hv⟩ := ordinary_chart hk hz.continuousAt hy hn hc
  have hf := pf_exact_differential hk hQ hn Y ht he hd hu
  rw [pfOperator_kernel hk hQ hn ht he, hv.self_of_nhds] at hf
  have hp := hf.scomp x hz.hasDerivAt
  have ha := hp.congr_of_eventuallyEq
    (show pathBracket k Q t z y =ᶠ[𝓝 x]
      (fun u => Q.eval u * Y u t / (u - t)^k) ∘ z by
       filter_upwards [hv] with r hr
       simp only [pathBracket, Function.comp_apply, hr])
  apply ha.congr_deriv
  rw [smul_eq_mul, pathOperator, pathDensity]
  ring

end HeunSpectralTrees.Periods
