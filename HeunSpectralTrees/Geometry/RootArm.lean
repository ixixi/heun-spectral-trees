module

public import HeunSpectralTrees.Geometry.TipLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A complete oriented radial arm with its terminal opening -/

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

variable {θ ε R x : ℝ} {F G₀ : ℂ}

structure RootArm (k : ℕ) (Q : Polynomial ℂ) (ξ : ℂ) (θ R c : ℝ) (z : ℝ → ℂ) : Prop where
  radius : 0 < R
  start : z 0 = 0
  norm : ∀ x ∈ Ioo (0:ℝ) R, ‖z x‖ = x
  continuous : ContinuousOn z (Ico 0 R)
  analytic : ∀ x ∈ Ioo (0:ℝ) R, AnalyticAt ℝ z x
  injective : InjOn z (Ico 0 R)
  direction : Tendsto z (𝓝[>] 0) (towardAngle θ)
  cover : ∀ᶠ b in towardAngle θ, IsTie k Q (ξ+b) → z ‖b‖ = b
  pairs : ∃ γ δ : ℝ → ℝ → ℂ,
    (∀ x ∈ Ioo (0:ℝ) R, OrientedPair k Q (ξ+z x) (deriv z x) (γ x) (δ x)) ∧
    ∀ g : ℝ → ℝ, (∀ᶠ x in 𝓝[>] 0, g x ∈ Ioo (0:ℝ) 1 ∧
      phase (2*π*g x) = terminalDirection (γ x) / terminalDirection (δ x)) →
      Tendsto g (𝓝[>] 0) (𝓝 c)

theorem RootInput.arm (H : RootInput k m Q P ξ) (hk : 1 < k)
    (ho : TipOrder k Q ξ d Γ α β) (i : Fin d) :
    ∃ R z, RootArm k Q ξ (tipMiddle α i) R
      (turnLift d β (i.val+1) - turnLift d β i.val) z := by
  classical
  obtain ⟨f,g,F,G,hp⟩ := H.tip_pair ho i
  obtain ⟨ε,R,hw⟩ := H.window ho i (hp.holds.mono fun _ hh => hh.1)
  obtain ⟨z,hz⟩ := hw.trace
  have hd := hz.direction ho i H
  refine ⟨R,z,hz.radius,hz.start,fun _ hx => (hz.points _ hx).2.1,hz.continuous H,
    fun _ hx => (hz.analytic H hx).1,hz.injective,hd,hz.cover H,?_⟩
  choose! A B hAB using fun x hx => hz.oriented H hk (x := x) hx
  refine ⟨A,B,fun x hx => (hAB x hx).1,fun g hg => hp.phase_limit ho i hd ?_ hg⟩
  filter_upwards [Ioo_mem_nhdsGT hz.radius] with x hx
  exact (hAB x hx).2

end HeunSpectralTrees.Geometry
