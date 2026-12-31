module

public import HeunSpectralTrees.Periods.RotationTrials
public import HeunSpectralTrees.Periods.CycleRotation
import Mathlib.Tactic.FieldSimp

/-! # Countable derivative-period locus on an actual rotated analytic arc -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t b : ℂ} {p g : ℂ → ℂ} {φ : ℝ → ℂ} {U : Set ℝ} {x : ℝ}

theorem trial_of_rotation (hd : Q.natDegree = k+1) (hb : b ≠ 0)
    (hu : IsOpen U) (hx : x ∈ U) (hφ : AnalyticAt ℝ φ x) (hi : InjOn φ U)
    (hp : IntegralPeriod k (Q.scaleRoots b) (b*φ x) p)
    (hn : ¬ p =ᶠ[𝓝 (b*φ x)] 0) (he : (p (b*φ x)).re = 0)
    (hg : (fun s => p (b*s)*b) =ᶠ[𝓝 (φ x)] g) :
    x ∈ trialSet (g ∘ φ) b := by
  have ha : AnalyticAt ℂ g (φ x) := (hp.unrotate hd hb).analytic.congr hg
  have hgn : ¬ g =ᶠ[𝓝 (φ x)] 0 := by
    intro h
    apply hn
    have hi' : Tendsto (fun s => b⁻¹*s) (𝓝 (b*φ x)) (𝓝 (φ x)) := by
      simpa only [inv_mul_cancel_left₀ hb] using
        (show Continuous (fun s : ℂ => b⁻¹*s) by fun_prop).tendsto (b*φ x)
    filter_upwards [hi'.eventually (hg.trans h)] with s hs
    change p (b*(b⁻¹*s))*b = 0 at hs
    rw [mul_inv_cancel_left₀ hb] at hs
    exact (mul_eq_zero.mp hs).resolve_right hb
  have ht : Tendsto φ (𝓝[≠] x) (𝓝[≠] φ x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hx)]
      with u hu' hu''
    exact fun e => hu' (hi hu'' hx e)
  refine ⟨(ha.restrictScalars (𝕜 := ℝ)).comp hφ,?_,?_⟩
  · intro h
    obtain ⟨_,h₁,h₂⟩ := ((ht.eventually
      (ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left hgn)).and
        (h.filter_mono nhdsWithin_le_nhds)).exists
    exact h₁ h₂
  · rw [Function.comp_apply,← hg.eq_of_nhds,mul_div_cancel_right₀ _ hb,he]

def rotationLocus (k : ℕ) (Q : ℂ[X]) (b : ℂ) (E : Set ℂ) :=
  {z ∈ (b * ·) '' E | ∃ p, IntegralPeriod k (Q.scaleRoots b) z p ∧ ¬ p =ᶠ[𝓝 z] 0 ∧ (p z).re = 0}

theorem rotation_arc (hk : 2 ≤ k) (hd : Q.natDegree = k+1)
    (hu : IsOpen U) (hφ : AnalyticOnNhd ℝ φ U) (hi : InjOn φ U) :
    ∃ E : Set ℂ, E.Countable ∧ ∀ b : ℂ, ‖b‖ = 1 → b ∉ E →
      (rotationLocus k Q b (φ '' U)).Countable := by
  obtain ⟨S,hS,hs⟩ := countable_periods hk Q
  choose B hc hB using fun g : ℂ → ℂ => rotation_trials (g ∘ φ)
  refine ⟨⋃ g ∈ S, B g,hS.biUnion (fun g _ => hc g),?_⟩
  intro b hb he
  have hb' : b ≠ 0 := norm_ne_zero_iff.mp (hb.trans_ne one_ne_zero)
  have h (g : ℂ → ℂ) (hg : g ∈ S) : (trialSet (g ∘ φ) b).Countable :=
    hB g b hb (fun h => he (mem_iUnion₂.mpr ⟨g,hg,h⟩))
  refine ((hS.biUnion h).image (fun a => b*φ a)).mono ?_
  rintro _ ⟨⟨_,⟨x,hx,rfl⟩,rfl⟩,p,hp,hn,h₀⟩
  obtain ⟨g,hg,hg'⟩ := hs _ _ (hp.unrotate hd hb')
  exact ⟨x,mem_iUnion₂.mpr ⟨g,hg,trial_of_rotation hd hb' hu hx
    (hφ x hx) hi hp hn h₀ hg'⟩,rfl⟩

end HeunSpectralTrees.Periods
