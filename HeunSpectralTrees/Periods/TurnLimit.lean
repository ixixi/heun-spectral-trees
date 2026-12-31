module

public import HeunSpectralTrees.Periods.TurnMean
public import HeunSpectralTrees.Periods.TurnEnds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-! # The expected total angular displacement of a shortest ray is zero -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Set Geometry Complex MeasureTheory Metric Selection
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ : ℝ → ℂ} {μ : ProbabilityMeasure ℂ}

theorem turnValue_mean (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    Integrable (turnValue γ) (μ : Measure ℂ) ∧
      (∫ w, turnValue γ w ∂(μ : Measure ℂ)) = 0 := by
  obtain ⟨r,R,hr,hR,hb⟩ := uniform_end_turn hγ hk hd hQ hm
  let a := fun n : ℕ ↦ min r (1/((n:ℝ)+1))
  let b := fun n : ℕ ↦ max R (n:ℝ)
  have ha (n : ℕ) : 0 < a n := lt_min hr (by positivity)
  have hab (n : ℕ) : a n ≤ b n :=
    (min_le_left _ _).trans (hR.trans (le_max_left _ _))
  have h₀ : Tendsto a atTop (𝓝 0) := by
    simpa only [min_eq_right hr.le] using
      (tendsto_const_nhds (x := r)).min (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h₁ : Tendsto b atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_max_right _ _) tendsto_natCast_atTop_atTop
  have hw := measure_eq_zero_iff_ae_notMem.mp (auxiliary_ray_null hγ hk hd hQ hm hs he)
  let F := fun n ↦ turnIntegral γ (a n) (b n)
  let H := fun w ↦ |turnIntegral γ r R w| + 4*π
  have hi : Integrable H (μ : Measure ℂ) :=
    (turn_mean hγ hk hd hQ hm hs he hr R).1.abs.add (integrable_const _)
  have hmeas (n) : AEStronglyMeasurable (F n) (μ : Measure ℂ) :=
    (turn_mean hγ hk hd hQ hm hs he (ha n) (b n)).1.aestronglyMeasurable
  have hb' : ∀ᵐ w ∂(μ : Measure ℂ), ∀ n, ‖F n w‖ ≤ H w := by
    filter_upwards [hw] with w hw' n
    obtain ⟨A,hc,hf,_⟩ := turnValue_spec hγ hk hd hQ hm hw'
    dsimp only [F,H]
    rw [Real.norm_eq_abs,turnIntegral_eq hγ hk hd hm hc hf hw' (ha n) (hab n),
      turnIntegral_eq hγ hk hd hm hc hf hw' hr hR]
    exact hb _ _ (ha n).le (min_le_left _ _) (le_max_left _ _) _ hw' _ hc hf
  have hlim : ∀ᵐ w ∂(μ : Measure ℂ), Tendsto (fun n ↦ F n w) atTop (𝓝 (turnValue γ w)) := by
    filter_upwards [hw] with w hw'
    obtain ⟨A,hc,hf,hA⟩ := turnValue_spec hγ hk hd hQ hm hw'
    have h₂ := (hc 0 le_rfl).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨h₀,Eventually.of_forall fun n ↦ (ha n).le⟩)
    have hh := (hA.comp h₁).sub h₂
    rw [add_sub_cancel_left] at hh
    exact hh.congr' (Eventually.of_forall fun n ↦
      (turnIntegral_eq hγ hk hd hm hc hf hw' (ha n) (hab n)).symm)
  have ht := tendsto_integral_filter_of_dominated_convergence H
    (Eventually.of_forall hmeas) (Eventually.of_forall fun n ↦ hb'.mono fun _ h ↦ h n) hi hlim
  exact ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hmeas hlim) (by
      filter_upwards [hlim,hb'] with w hw' hw''
      exact le_of_tendsto hw'.norm (Eventually.of_forall hw'')),
    tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
      (Eventually.of_forall fun n ↦ (turn_mean hγ hk hd hQ hm hs he (ha n) (b n)).2)⟩

end HeunSpectralTrees.Periods
