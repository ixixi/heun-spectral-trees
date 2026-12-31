module

public import HeunSpectralTrees.Geometry.TipGerm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Identification with the moments of the two shortest rays -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open Planar
open scoped Real
variable {d : ℕ} {Γ : Fin d ≃ LocalRay k Q ξ} {α β : ℕ → ℝ} {v : ℂ} {a : ℝ}

open Selection
variable {f g : ℂ → ℂ} {b : ℂ}

theorem RootInput.moment_of_winner (H : RootInput k m Q P ξ) (hk : 1 < k)
    (hn : γ ≠ δ)
    (hγ : IsShortestRay k Q (ξ+b) γ) (hδ : IsShortestRay k Q (ξ+b) δ)
    (hex : ∀ η, IsShortestRay k Q (ξ+b) η → η = γ ∨ η = δ)
    (he : Complex.exp (g b) = terminalCoefficient δ)
    (hq : Q.eval (ξ+b) ≠ 0) (hf : AnalyticAt ℂ f b) (hg : AnalyticAt ℂ g b)
    (h : ∀ᶠ z in 𝓝 b, ∀ η, IsShortestRay k Q (ξ+z) η →
      Complex.exp (f z) = terminalCoefficient η ∨ Complex.exp (g z) = terminalCoefficient η) :
    deriv f b = (k:ℂ)⁻¹ * rayMoment γ (ξ+b) := by
  obtain ⟨F,hF⟩ := exists_sideField H.hk H.hd H.hQ H.hM hq
  let i : LocalRay k Q (ξ+b) := ⟨γ,hγ⟩
  let j : LocalRay k Q (ξ+b) := ⟨δ,hδ⟩
  let A := fun z : ℂ => ξ+z
  have ha : AnalyticAt ℂ A b := analyticAt_const.add analyticAt_id
  have h₀ : HasDerivAt A 1 b := (hasDerivAt_id' b).const_add ξ
  have hv (l : LocalRay k Q (ξ+b)) :
      deriv (F l ∘ A) b = (k:ℂ)⁻¹ * rayMoment l.val (ξ+b) := by
    simpa only [mul_one] using! ((hF.variation l).comp b h₀).deriv
  have hd : deriv (F i ∘ A) b ≠ deriv (F j ∘ A) b := by
    rw [hv,hv]
    exact fun e => Energy.distinct_rayMoment hγ hδ hk H.hd H.hQ H.hM hq hn
      (mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr H.hk.ne')) e)
  have hd' : Complex.exp (F i (ξ+b)) ≠ Complex.exp (g b) := by
    rw [he,hF.terminal]
    exact fun e => hn (hγ.eq_of_terminal hδ H.hk H.hd H.hQ H.hM (congrArg unitDirection e))
  refine (winner_germ hf hg
    ((hF.analytic i).comp (f := A) ha) ((hF.analytic j).comp (f := A) ha)
    ((hF.value i).trans (hF.value j).symm) hd hd' ?_).trans (hv i)
  filter_upwards [h,ha.continuousAt.eventually hF.height,ha.continuousAt.eventually hF.realize]
    with z hz hh hr hij
  have hmax : (F i (A z)).re = metricHeight k Q (A z) := by
    apply le_antisymm (hh.2 (mem_range_self i))
    obtain ⟨l,hl⟩ := hh.1
    rw [← hl]
    rcases (hex _ l.property).imp (show l.val = γ → l = i from fun e => Subtype.ext e)
        (show l.val = δ → l = j from fun e => Subtype.ext e) with rfl|rfl
    · exact le_rfl
    · exact hij
  obtain ⟨η,hη,he'⟩ := hr _ hmax
  rw [Function.comp_apply,he']
  exact hz _ hη

theorem TipPairAt.swap (h : TipPairAt k Q ξ f g b) :
    ∀ δ, IsShortestRay k Q (ξ+b) δ →
    Complex.exp (g b) = terminalCoefficient δ ∨ Complex.exp (f b) = terminalCoefficient δ :=
  fun _ hδ => (h.winners _ hδ).symm

end HeunSpectralTrees.Geometry
