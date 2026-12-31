module

public import HeunSpectralTrees.Periods.Slice
import Mathlib.Tactic.Ring

/-! # The two equalities which describe an ordinary edge -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {A B : ℂ → ℂ}

structure PairAt (k : ℕ) (Q : ℂ[X]) (t : ℂ) (γ δ : ℝ → ℂ) : Prop where
  regular : Q.eval t ≠ 0
  first : IsShortestRay k Q t γ
  second : IsShortestRay k Q t δ
  exhaust : ∀ η, IsShortestRay k Q t η → η = γ ∨ η = δ
  distinct : rayMoment γ t ≠ rayMoment δ t

structure TwoBranches (k : ℕ) (Q : ℂ[X]) (t : ℂ) (γ δ : ℝ → ℂ) (A B : ℂ → ℂ) : Prop where
  left : AnalyticAt ℂ A t
  right : AnalyticAt ℂ B t
  phase₁ : exp (-A t) = terminalCoefficient γ
  phase₂ : exp (-B t) = terminalCoefficient δ
  variation₁ : HasDerivAt A (-((k:ℂ)⁻¹*rayMoment γ t)) t
  variation₂ : HasDerivAt B (-((k:ℂ)⁻¹*rayMoment δ t)) t
  equal : (A t).re = (B t).re
  different : deriv A t ≠ deriv B t
  height : ∀ᶠ s in 𝓝 t, metricHeight k Q s = max (-(A s).re) (-(B s).re)
  tie : ∀ᶠ s in 𝓝 t, IsTie k Q s ↔ (A s).re = (B s).re

theorem two_branches (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (h : PairAt k Q t γ δ) :
    ∃ A B : ℂ → ℂ, TwoBranches k Q t γ δ A B := by
  obtain ⟨F,ha,h₀,hv,hg,hx,hi⟩ := fixed_variation hk hd hQ hm h.regular
  let Y := {η // IsShortestRay k Q t η}
  let i : Y := ⟨γ,h.first⟩
  let j : Y := ⟨δ,h.second⟩
  have hn : i ≠ j := fun e => h.distinct (congrArg (fun l : Y => rayMoment l.val t) e)
  have ho (l : Y) : l = i ∨ l = j := (h.exhaust l.val l.property).imp Subtype.ext Subtype.ext
  refine ⟨-F i,-F j,(ha i).neg,(ha j).neg,?_,?_,(hv i).neg,(hv j).neg,?_,?_,?_,?_⟩
  · simpa only [Pi.neg_apply,neg_neg] using hx i
  · simpa only [Pi.neg_apply,neg_neg] using hx j
  · simp only [Pi.neg_apply,neg_re,h₀]
  · rw [(hv i).neg.deriv,(hv j).neg.deriv,ne_eq,neg_inj]
    exact fun e => h.distinct (mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne')) e)
  · filter_upwards [hg] with s hs
    simp only [Pi.neg_apply,neg_re,neg_neg]
    apply le_antisymm _ (max_le (hs.2 (mem_range_self i)) (hs.2 (mem_range_self j)))
    obtain ⟨l,hl⟩ := hs.1
    rw [← hl]
    rcases ho l with h'|h' <;> rw [h']
    · exact le_max_left _ _
    · exact le_max_right _ _
  · filter_upwards [hi,hg] with s hs hg'
    rw [hs,Pi.neg_apply,Pi.neg_apply,neg_re,neg_re,neg_inj]
    constructor
    · rintro ⟨a,b,hn',h₁,h₂⟩
      rcases ho a with a₁|a₁ <;> rcases ho b with b₁|b₁ <;> subst a b
      · exact False.elim (hn' rfl)
      · exact h₁.trans h₂.symm
      · exact h₂.trans h₁.symm
      · exact False.elim (hn' rfl)
    · intro he
      obtain ⟨l,hl⟩ := hg'.1
      refine ⟨i,j,hn,?_⟩
      rcases ho l with h'|h' <;> rw [h'] at hl
      · exact ⟨hl,he.symm.trans hl⟩
      · exact ⟨he.trans hl,hl⟩

end HeunSpectralTrees.Periods
