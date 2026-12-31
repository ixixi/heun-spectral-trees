module

public import HeunSpectralTrees.Geometry.AnnularLeading
public import HeunSpectralTrees.Geometry.AnnularTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous analytic annular solutions with normalized leading terms -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {α : ℝ} {k : ℕ} {H B : ℂ → ℂ} {r : ℂ}

def annularForm (k : ℕ) (H : ℂ → ℂ) (p : AnnularPair) : ℂ :=
  H p.1*binomialRoot k p.2

theorem annularForm_analytic (k : ℕ) (hH : AnalyticAt ℂ H 0) :
    AnalyticAt ℂ (annularForm k H) 0 :=
  (hH.comp (g := H) (f := fun q : AnnularPair => q.1)
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (0:AnnularPair))).mul
    ((analytic_binomialRoot k).comp (g := binomialRoot k) (f := fun q : AnnularPair => q.2)
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0:AnnularPair)))

theorem solve_annular (hα : 0 < α) (hα' : α ≤ 1)
    (hH : AnalyticAt ℂ H 0) (hB : AnalyticAt ℂ B 0)
    (hr : ((α:ℂ)-1)*r = 0)
    (he : ∀ᶠ u in 𝓝 (0:ℂ), (1-(α:ℂ))*B u + u*deriv B u =
      -dslope (binomialRoot k) 0 u + r) :
    ∃ V R : AnnularPair → ℂ, AnalyticAt ℂ V 0 ∧ AnalyticAt ℂ R 0 ∧
      (∀ y, V (0,y) = H 0 * ((α:ℂ)⁻¹ + y*B y) ∧ R (0,y) = H 0 * (r*y)) ∧
      (α < 1 → ∀ p, R p = 0) ∧
      ∀ᶠ p in 𝓝 (0:AnnularPair), SolvesDilation α (annularForm k H) V R p := by
  let f := annularForm k (fun z => H z-H 0)
  have hf : AnalyticAt ℂ f 0 := annularForm_analytic k (hH.sub analyticAt_const)
  have h₀ (y) : f (0,y) = 0 := by simp [f,annularForm]
  obtain ⟨U,S,hU,hS,hUS,hzero,hsol⟩ := solve_vertical hf h₀ hα hα'
  refine ⟨fun p => H 0 * verticalMain α B p + U p,
    fun p => H 0 * verticalResidue r p + S p,
    (analyticAt_const.mul (verticalMain_analytic α hB)).add hU,
    (analyticAt_const.mul (verticalResidue_analytic r)).add hS,?_,?_,?_⟩
  · intro y
    dsimp only
    rw [(hUS y).1,(hUS y).2,add_zero,add_zero]
    exact ⟨rfl,rfl⟩
  · intro ha p
    have hn : (α:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha.ne)
    dsimp only
    rw [hzero ha p,verticalResidue,(mul_eq_zero.mp hr).resolve_left hn,zero_mul,mul_zero,add_zero]
  · have ht : Tendsto Prod.snd (𝓝 (0:AnnularPair)) (𝓝 (0:ℂ)) := continuous_snd.tendsto _
    filter_upwards [hsol,ht.eventually hB.eventually_analyticAt,ht.eventually he] with p hp hb hu
    have hh := ((vertical_solution hα hr hb hu).const_mul (H 0)).add hp
    have hfun : (fun q => H 0 * binomialRoot k q.2+f q) = annularForm k H := by
      funext q
      unfold f annularForm
      ring
    rwa [hfun] at hh

end HeunSpectralTrees.Geometry
