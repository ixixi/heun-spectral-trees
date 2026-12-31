module

public import HeunSpectralTrees.Periods.Selected
public import HeunSpectralTrees.Periods.Unicity
import Mathlib.Tactic.Ring

/-! # Differences of regular relative actions and the homogeneous equation -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ}

theorem period_difference {A B C D : ℂ → ℂ}
    (hc : AnalyticAt ℂ C t) (hd : AnalyticAt ℂ D t)
    (ha : ∀ᶠ s in 𝓝 t, pfOperator k Q C s = -1/((k:ℂ)-1) ∧ HasDerivAt A (-C s) s)
    (hb : ∀ᶠ s in 𝓝 t, pfOperator k Q D s = -1/((k:ℂ)-1) ∧ HasDerivAt B (-D s) s) :
    ∀ᶠ s in 𝓝 t, -(A s).re - (-(B s).re) = -((A-B) s).re ∧
      HasDerivAt (A-B) (-((C-D) s)) s ∧ pfOperator k Q (C-D) s = 0 := by
  filter_upwards [ha,hb,hc.eventually_analyticAt,hd.eventually_analyticAt] with s h₁ h₂ h₃ h₄
  refine ⟨by simp only [Pi.sub_apply,Complex.sub_re]; ring,?_,?_⟩
  · exact (h₁.2.sub h₂.2).congr_deriv (by rw [Pi.sub_apply]; ring)
  · rw [pf_sub k Q h₃ h₄,h₁.1,h₂.1,sub_self]

theorem shortest_period_difference (hγ : Geometry.IsShortestRay k Q t γ)
    (hδ : Geometry.IsShortestRay k Q t δ) (hk : 2 ≤ k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0) :
    ∀ᶠ (r : ℝ) in 𝓝[>] 0, ∀ᶠ R in atTop,
      ∃ G F H J : ℂ → ℂ,
        let A := rayAction k Q t γ r R G F - rayAction k Q t δ r R H J
        let C := rayC k Q t γ r R G F - rayC k Q t δ r R H J
        AnalyticAt ℂ A t ∧ AnalyticAt ℂ C t ∧ (A t).re = 0 ∧
        C t = (k:ℂ)⁻¹ * (Selection.rayMoment γ t - Selection.rayMoment δ t) ∧
        ∀ᶠ s in 𝓝 t, HasDerivAt A (-C s) s ∧ pfOperator k Q C s = 0 := by
  filter_upwards [shortest_action_pf hγ hk hd hQ hm ht,shortest_action_pf hδ hk hd hQ hm ht]
    with r hr hr'
  filter_upwards [hr,hr'] with R hR hR'
  obtain ⟨G,F,ha,hc,hh,hm₁,h₁⟩ := hR
  obtain ⟨H,J,hb,hd',hh',hm₂,h₂⟩ := hR'
  refine ⟨G,F,H,J,ha.sub hb,hc.sub hd',?_,?_,?_⟩
  · rw [Pi.sub_apply,Complex.sub_re,sub_eq_zero]
    exact neg_injective (hh.trans hh'.symm)
  · rw [Pi.sub_apply,hm₁,hm₂,mul_sub]
  · exact (period_difference hc hd' (h₁.mono fun _ h => ⟨h.1,h.2.1⟩)
      (h₂.mono fun _ h => ⟨h.1,h.2.1⟩)).mono fun _ h => h.2

end HeunSpectralTrees.Periods
