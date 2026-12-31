module

public import HeunSpectralTrees.Periods.Cauchy
public import HeunSpectralTrees.Periods.Support
public import HeunSpectralTrees.Periods.ExteriorPF
public import HeunSpectralTrees.Selection.ZeroMeasures

/-! # The inhomogeneous equation off a compact set with connected complement -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Set Metric Selection
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {F : ℂ → ℂ} {T : Set ℂ}

theorem pf_analytic (k : ℕ) (Q : ℂ[X]) (ha : AnalyticOnNhd ℂ F T) :
    AnalyticOnNhd ℂ (pfOperator k Q F) T := by
  intro t ht
  unfold pfOperator
  apply Finset.analyticAt_fun_sum
  intro i _
  rw [iteratedDeriv_eq_iterate]
  exact (analyticAt_const.mul (analyticAt_id.aeval_polynomial _)).mul
    ((ha t ht).iterated_deriv _)

theorem pf_off {μ : Measure ℂ} [IsFiniteMeasure μ] (hs : μ.support ⊆ T)
    (ht : IsCompact T) (hc : IsPreconnected Tᶜ) (he : solvesExterior k Q μ) :
    ∀ z ∈ Tᶜ, pfOperator k Q (cauchy μ) z = -1/((k:ℂ)-1) := by
  have hu : ∀ᶠ z in cobounded ℂ, z ∈ Tᶜ := by
    rw [Metric.cobounded_eq_cocompact]
    exact ht.compl_mem_cocompact
  obtain ⟨u,hu',hh⟩ := (hu.and (eventually_cobounded_neighborhood he)).exists
  exact fun z hz => (pf_analytic k Q (cauchy_analytic hs)).eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ => -1/((k:ℂ)-1)) (fun _ _ => analyticAt_const) hc hu' hh hz

end HeunSpectralTrees.Periods
