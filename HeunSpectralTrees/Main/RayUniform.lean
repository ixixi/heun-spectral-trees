module

public import HeunSpectralTrees.Main.RaySpacing
import Mathlib.Tactic.Linarith

/-! # A bound independent of the polynomial, the point, and the triple -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Polynomial Set Filter Topology Complex
open scoped Real

def periodRatio (γ δ ε : ℝ → ℂ) (t : ℂ) : ℂ :=
  (Selection.rayMoment ε t - Selection.rayMoment γ t) /
    (Selection.rayMoment δ t - Selection.rayMoment γ t)

theorem periodRatio_bound {k : ℕ} (hk : 1 < k) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Q : ℂ[X]} {t : ℂ} {γ δ ε : ℝ → ℂ} {a b d : ℝ},
      IsShortestRay k Q t γ → IsShortestRay k Q t δ → IsShortestRay k Q t ε →
      Q.natDegree = k+1 → Q.Monic → (∀ z, Q.rootMultiplicity z < k) → Q.eval t ≠ 0 →
      Starts γ t a → Starts δ t b → Starts ε t d → a < b → b < d → d < a+2*π →
      2*(π/k) < coneExponent k * (b-a) → ‖periodRatio γ δ ε t‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := uniform_ratio_bound k
  refine ⟨B,hB,?_⟩
  intro Q t γ δ ε a b d hγ hδ hε hd hQ hm hq ha hb hc hab hbd hda hgap
  obtain ⟨m,n,p,hm₁,hn₁,hp₁,hs,h₁,h₂,_⟩ :=
    three_gaps hγ hδ hε (by omega) hd hQ hm hq ha hb hc hab hbd hda
  have hm' : 1 < m := by
    by_contra! hh
    rw [h₁,show m = 1 by omega,Nat.cast_one,mul_one] at hgap
    exact lt_irrefl _ hgap
  have hd' := distinct_rayMoment hγ hδ hk hd hQ hm hq
    (rays_ne ha hb ⟨by linarith,by linarith⟩)
  have he' := distinct_rayMoment hγ hε hk hd hQ hm hq
    (rays_ne ha hc ⟨by linarith,by linarith⟩)
  exact h m n hm' (by omega) (by omega) _ _ _ hd'.symm he'.symm
    (triple_energy hγ hδ hε hk hd hQ hm hq ha hb hc hab hbd hda h₁ h₂ (by omega))

end HeunSpectralTrees.Energy
