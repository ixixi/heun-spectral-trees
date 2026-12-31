module

public import HeunSpectralTrees.Geometry.MotionMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint continuity of the time derivative in the moving charts -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ δ : ℝ → ℂ} {s x y r ρ : ℝ}
    {A B : Marked k → ℝ → ℂ} {U G : Marked k × ℂ → ℂ}

variable {C : Marked k → ℂ} {J : ℂ → ℂ}

def flowSpeed (U G : Marked k × ℂ → ℂ) (p : Marked k) (γ : ℝ → ℂ)
    (C : Marked k → ℂ) (q : Marked k) (t : ℝ) : ℂ :=
  deriv (fun z => G (q,z)) (U (p,γ t)+C q) *
    (deriv (fun z => U (p,z)) (γ t)*deriv γ t)

theorem FlowAt.deriv_near (h : FlowAt p γ s U G C J) (hγ : RayAt p γ)
    (hk : 0 < k) (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hs : 0 < s) :
    ∀ᶠ q : Marked k × ℝ in 𝓝 (p,s),
      HasDerivAt (chartFlow U G p γ C q.1) (flowSpeed U G p γ C q.1 q.2) q.2 := by
  filter_upwards [h.point hγ,(continuous_snd.tendsto (p,s)).eventually (Ioi_mem_nhds hs)]
    with q hq ht
  have hd := hγ.differentiableAt hk (natDegree_rootPolynomial p.1) hm ht
  have hu := ((analytic_at_slice hq.2.1).differentiableAt.hasDerivAt.comp q.2
    hd.hasDerivAt).add_const (C q.1)
  exact (analytic_at_slice hq.2.2.1).differentiableAt.hasDerivAt.comp
    (h := fun t => U (p,γ t)+C q.1) q.2 hu

theorem FlowAt.velocity (h : FlowAt p γ s U G C J) (hγ : RayAt p γ)
    (hk : 0 < k) (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hs : 0 < s) :
    ContinuousAt (fun q : Marked k × ℝ => deriv (chartFlow U G p γ C q.1) q.2) (p,s) := by
  have hu := (analytic_at_slice h.forward.self_of_nhds.2.1)
  have h₁ : Tendsto (fun q : Marked k × ℝ => γ q.2) (𝓝 (p,s)) (𝓝 (γ s)) :=
    (hγ.2.1.tendsto _).comp (continuous_snd.tendsto _)
  have h₂ := (hu.continuousAt.tendsto.comp h₁).add
    (h.shift.continuousAt.tendsto.comp (continuous_fst.tendsto (p,s)))
  have h₃ := (continuous_fst.tendsto (p,s)).prodMk_nhds h₂
  simp only [h.zero,add_zero] at h₃
  have h₄ := (vertical_analytic h.inverse.self_of_nhds.1).continuousAt.tendsto.comp h₃
  have h₅ := (hγ.acceleration hk (natDegree_rootPolynomial p.1) hm hs).continuousAt.tendsto.comp
    (continuous_snd.tendsto (p,s))
  have h₆ := h₄.mul ((hu.deriv.continuousAt.tendsto.comp h₁).mul h₅)
  have hv : ContinuousAt (Function.uncurry (flowSpeed U G p γ C)) (p,s) := by
    unfold ContinuousAt Function.uncurry flowSpeed
    simp only [h.zero,add_zero]
    exact h₆
  exact hv.congr_of_eventuallyEq ((h.deriv_near hγ hk hm hs).mono fun _ hh => hh.deriv)

end HeunSpectralTrees.Geometry
