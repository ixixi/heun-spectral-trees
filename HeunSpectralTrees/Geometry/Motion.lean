module

public import HeunSpectralTrees.Geometry.AnalyticSample
public import HeunSpectralTrees.Geometry.MovingVelocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continued geodesics at bounded arclength times -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ δ : ℝ → ℂ} {s x y r ρ : ℝ}
    {A B : Marked k → ℝ → ℂ} {U G : Marked k × ℂ → ℂ}

structure MotionRegular (p : Marked k) (γ : ℝ → ℂ) (s : ℝ)
    (A : Marked k → ℝ → ℂ) : Prop where
  base_near : A p =ᶠ[𝓝 s] γ
  regular : ∀ᶠ q : Marked k × ℝ in 𝓝 (p,s), ContinuousAt (Function.uncurry A) q ∧
      DifferentiableAt ℝ (A q.1) q.2 ∧
      (A q.1 q.2-q.1.2)*(deriv (A q.1) q.2)^k = (rootPolynomial q.1.1).eval (A q.1 q.2)
  velocity : ContinuousAt (fun q : Marked k × ℝ => deriv (A q.1) q.2) (p,s)
  local_inj : ∀ᶠ q : Marked k × ℝ × ℝ in 𝓝 (p,s,s),
    A q.1 q.2.1 = A q.1 q.2.2 → q.2.1 = q.2.2

structure MotionTo (p : Marked k) (γ : ℝ → ℂ) (s : ℝ)
    (A : Marked k → ℝ → ℂ) : Prop where
  positive : 0 < s
  base : ∀ t ≤ s, A p t = γ t
  point : ∀ t ≤ s, ContinuousAt (Function.uncurry A) (p,t)
  edge : ∀ᶠ q in 𝓝 p, ContinuousOn (A q) (Iic s) ∧ ∀ t ≤ 0, A q t = q.2
  local_inj : ∀ t ∈ Icc 0 s, ∀ᶠ q : Marked k × ℝ × ℝ in 𝓝 (p,t,t),
    0 ≤ q.2.1 → 0 ≤ q.2.2 → A q.1 q.2.1 = A q.1 q.2.2 → q.2.1 = q.2.2
  station : ∀ t ∈ Ioc 0 s, MotionRegular p γ t A
  end_analytic : AnalyticAt ℂ (fun q => A q s) p
  end_sample : SampleHistory p γ s (fun q => A q s)
  cost : ∀ᶠ q in 𝓝 p, distanceTo k (rootPolynomial q.1) q.2 q.2 {A q s} ≤ s
  nearby : ∀ᶠ q in 𝓝 (p,γ), RayAt q.1 q.2 → q.2 s = A q.1 s

theorem MotionTo.last (h : MotionTo p γ s A) : MotionRegular p γ s A :=
  h.station s ⟨h.positive,le_rfl⟩

def StartsIn (U G : Marked k × ℂ → ℂ) (p : Marked k) (γ : ℝ → ℂ)
    (A : Marked k → ℝ → ℂ) : Prop :=
  ∀ᶠ q : Marked k × ℝ in 𝓝 (p,(0:ℝ)), 
    A q.1 q.2 = G (q.1,U (p,γ q.2)) ∧ U (q.1,A q.1 q.2) = U (p,γ q.2) ∧ G (p,U (p,γ q.2)) = γ q.2

end HeunSpectralTrees.Geometry
