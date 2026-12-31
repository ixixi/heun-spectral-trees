module

public import HeunSpectralTrees.Selection.ChartIdentity
public import HeunSpectralTrees.Geometry.Ratio
import Mathlib.Tactic.Linarith

/-! # A shortest ray is an ascent line for every auxiliary probability -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ : ℝ → ℂ} {s : ℝ} {μ : ProbabilityMeasure ℂ}

theorem ray_ascent (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) (hp : 0 ≤ s) :
    auxiliaryPotential μ (γ s) = auxiliaryPotential μ t+s := by
  obtain ⟨L,h₁,h₂,h₃,h₄⟩ := (hγ.2.2.2.and ((auxiliary_high_iff hk hd hQ hm hs he).and
    ((auxiliary_level_cost hk hd hQ hm hs he t).and
      ((levelCost_tendsto hk hd hQ hm t).eventually (eventually_ge_atTop s))))).exists
  let u := levelCost k Q t L
  have hL : auxiliaryPotential μ (γ u) = L := (h₂ _).mp h₁
  have hu : u = L - auxiliaryPotential μ t := h₃
  have hsu : s ≤ u := h₄
  have hlo := auxiliaryPotential_diff hk hd hm hs he (γ s) (γ u)
  have hhi := auxiliaryPotential_diff hk hd hm hs he (γ 0) (γ s)
  rw [hγ.2.2.1 s u hp hsu,hL] at hlo
  rw [hγ.2.2.1 0 s le_rfl hp,hγ.1 0 le_rfl] at hhi
  linarith

theorem ray_affine_envelope (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) (hp : 0 < s) :
    ∃ (F : ℂ → ℂ) (B : Set ℂ) (c : ℂ → ℝ), AnalyticAt ℂ F (γ s) ∧ F (γ s) = 0 ∧
      (∀ᶠ z in 𝓝 (γ s), IsFlatAt (density k Q t) F z) ∧ B.Finite ∧
      (∀ a ∈ B, ‖a‖ = 1) ∧
      ∀ᶠ z in 𝓝 (γ s), IsGreatest ((fun a ↦ c a + (F z*a).re) '' B) (auxiliaryPotential μ z) := by
  obtain ⟨ht,hq⟩ := hγ.regular hk hd hm hp
  obtain ⟨r,w,hr,_,hw,hi,hf,hq',ht',F,hF₀,_,hF⟩ := regular_inverse hk ht hq
  obtain ⟨B,c,hB,hfin,hmax⟩ := auxiliary_envelope hk isOpen_ball (convex_ball 0 r) hw hi hq' hf hs he
  have hflat := hF.mono fun _ h ↦ h.2.2.1
  have ha : AnalyticAt ℂ F (γ s) := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hflat.mono fun _ hx => by obtain ⟨_,_,d,hh,_⟩ := hx; exact hh.differentiableAt)
  refine ⟨F,B,c,ha,hF₀,hflat,hfin,fun _ h ↦ norm_eq_one_of_pow_eq_one (hB h) hk.ne',?_⟩
  filter_upwards [hF] with z hz
  have hmz := hmax _ hz.1
  have ht'' := ht' _ hz.1
  have hq'' := hq' _ hz.1
  rw [hz.2.1] at hmz ht'' hq''
  rw [auxiliaryPotential_eq (auxiliary_regular hk hd hm ht'' hq'' hs he).1]
  exact hmz

end HeunSpectralTrees.Periods
