module

public import HeunSpectralTrees.Periods.Slice
public import HeunSpectralTrees.Periods.Jump
import Mathlib.Tactic.Ring

/-! # Values of the action, including its winding, and of the derivative period -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {A B : ℂ → ℂ}
    {μ : ProbabilityMeasure ℂ} {c : ℝ}

theorem relative_value (hγ : IsShortestRay k Q t γ)
    (hk : 2 ≤ k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0)
    (ha : exp (-A t) = terminalCoefficient γ)
    (hd' : HasDerivAt A (-((k:ℂ)⁻¹*rayMoment γ t)) t) :
    ∀ᶠ (r : ℝ) in 𝓝[>] 0, ∀ᶠ R in atTop, ∃ (G F : ℂ → ℂ) (n : ℤ),
      A t = rayAction k Q t γ r R G F t + n*(2*Real.pi*I) ∧
      -deriv A t = rayC k Q t γ r R G F t ∧
      (∀ᶠ s in 𝓝 t, pfOperator k Q (rayC k Q t γ r R G F) s = -1/((k:ℂ)-1) ∧
        HasDerivAt (rayAction k Q t γ r R G F) (-rayC k Q t γ r R G F s) s) := by
  filter_upwards [shortest_action_phase hγ hk hd hQ hm ht] with r hr
  filter_upwards [hr] with R hR
  obtain ⟨G,F,_,_,_,hc,h₀,h⟩ := hR
  have he := ha.trans h₀.symm
  rw [exp_neg,exp_neg,inv_inj] at he
  obtain ⟨n,hn⟩ := exp_eq_exp_iff_exists_int.mp he
  exact ⟨G,F,n,hn,by rw [hd'.deriv,neg_neg,hc],h.mono fun _ hx => ⟨hx.1,hx.2.1⟩⟩

theorem selected_cauchy_value (hγ : IsShortestRay k Q t γ)
    (hk : 2 ≤ k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0)
    (hs : IsCompact (μ : Measure ℂ).support) (hn : t ∉ (μ : Measure ℂ).support)
    (he : logKernel μ =ᶠ[𝓝 t] fun s => metricHeight k Q s - c) :
    ∀ᶠ (r : ℝ) in 𝓝[>] 0, ∀ᶠ R in atTop, ∃ G F : ℂ → ℂ,
      cauchy μ t = rayC k Q t γ r R G F t ∧
      exp (-rayAction k Q t γ r R G F t) = terminalCoefficient γ ∧
      HasDerivAt (rayAction k Q t γ r R G F) (-cauchy μ t) t := by
  filter_upwards [shortest_action_phase hγ hk hd hQ hm ht] with r hr
  filter_upwards [hr] with R hR
  obtain ⟨G,F,_,_,_,hc,h₀,h⟩ := hR
  have hx := (shortest_cauchy (by omega) hd hQ hm ht hs hn he hγ).trans hc.symm
  exact ⟨G,F,hx,h₀,by rw [hx]; exact h.self_of_nhds.2.1⟩

end HeunSpectralTrees.Periods
