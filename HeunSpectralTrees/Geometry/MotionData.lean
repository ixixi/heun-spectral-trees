module

public import HeunSpectralTrees.Geometry.MotionRegular
public import HeunSpectralTrees.Geometry.MotionCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Properties of the last point of the continued path -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ δ : ℝ → ℂ} {s x y r ρ : ℝ}
    {A B : Marked k → ℝ → ℂ} {U G : Marked k × ℂ → ℂ}

def MotionSample (p : Marked k) (γ : ℝ → ℂ) (s : ℝ) (g : Marked k → ℂ) : Prop :=
  AnalyticAt ℂ g p ∧ g p = γ s ∧ SampleHistory p γ s g ∧
    (∀ᶠ q in 𝓝 p, distanceTo k (rootPolynomial q.1) q.2 q.2 {g q} ≤ s) ∧
    ∀ᶠ q in 𝓝 (p,γ), RayAt q.1 q.2 → q.2 s = g q.1

theorem MotionTo.sample (h : MotionTo p γ s A) :
    MotionSample p γ s (fun q => A q s) :=
  ⟨h.end_analytic,h.base _ le_rfl,h.end_sample,h.cost,h.nearby⟩

structure MotionStart (p : Marked k) (U G : Marked k × ℂ → ℂ) : Prop where
  forward_zero : ∀ q, U (q,q.2) = 0
  inverse_zero : ∀ᶠ q in 𝓝 p, G (q,0) = q.2
  forward : ∀ᶠ q in 𝓝 (p,p.2), AnalyticAt ℂ U q ∧ G (q.1,U q) = q.2 ∧
        (coneExponent k:ℂ)^k * U q * deriv (fun z => U (q.1,z)) q.2 ^ k =
          (q.2-q.1.2) / (rootPolynomial q.1.1).eval q.2
  inverse : ∀ᶠ q in 𝓝 (p,(0:ℂ)), AnalyticAt ℂ G q ∧ U (q.1,G q) = q.2 ∧
        (G q-q.1.2) / (rootPolynomial q.1.1).eval (G q) *
          deriv (fun z => G (q.1,z)) q.2 ^ k = (coneExponent k:ℂ)^k * q.2

theorem MotionStart.flow (h : MotionStart p U G) (hγ : RayAt p γ) :
    ∀ᶠ s in 𝓝 (0:ℝ), FlowAt p γ s U G (fun _ => 0) (fun z => (coneExponent k:ℂ)^k*z) := by
  have ht : Tendsto (fun s => (p,γ s)) (𝓝 0) (𝓝 (p,p.2)) := by
    simpa only [hγ.1 0 le_rfl] using! (continuous_const (y := p)).prodMk hγ.2.1 |>.tendsto 0
  have hu := h.forward.self_of_nhds.1.continuousAt.tendsto.comp ht
  rw [h.forward_zero] at hu
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr h.forward),
    (tendsto_const_nhds.prodMk_nhds hu).eventually (eventually_eventually_nhds.mpr h.inverse)]
    with t ht' hu'
  exact ⟨analyticAt_const,rfl,fun _ z => by rw [add_zero],
    ht'.mono fun _ hh => ⟨hh.2.1,hh.1,hh.2.2⟩,hu'.mono fun _ hh => ⟨hh.1,hh.2.1⟩⟩

end HeunSpectralTrees.Geometry
