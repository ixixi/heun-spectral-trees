module

public import HeunSpectralTrees.Geometry.JointCone

/-! # Chart data for differentiating a continued arclength sample -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Set Filter
open scoped Topology

variable {k : ℕ}

/-- A finite sequence of charts covering the original minimizing ray
up to a given time. In each regular chart the flat displacement stays
constant as the parameters move. -/
inductive SampleHistory (p : Marked k) (γ : ℝ → ℂ) : ℝ → (Marked k → ℂ) → Prop where
  | initial {s : ℝ} {g : Marked k → ℂ} {U : Marked k × ℂ → ℂ}
      (hs : 0 < s) (hg : AnalyticAt ℂ g p) (hbase : g p = γ s)
      (hzero : ∀ q, U (q,q.2) = 0)
      (hu : ∀ t ∈ Icc 0 s, ∀ᶠ z in 𝓝 (p,γ t), AnalyticAt ℂ U z ∧
        (coneExponent k:ℂ)^k * U z * deriv (fun w => U (z.1,w)) z.2 ^ k =
          (z.2-z.1.2) / (rootPolynomial z.1.1).eval z.2)
      (he : ∀ᶠ q in 𝓝 p, U (q,g q) = U (p,γ s)) :
      SampleHistory p γ s g
  | step {x y : ℝ} {f g : Marked k → ℂ} {U : Marked k × ℂ → ℂ}
      (before : SampleHistory p γ x f) (hx : 0 < x) (hxy : x ≤ y)
      (hf : AnalyticAt ℂ f p) (hbase : f p = γ x)
      (hg : AnalyticAt ℂ g p) (hnext : g p = γ y)
      (hu : ∀ t ∈ Icc x y, ∀ᶠ z in 𝓝 (p,γ t), AnalyticAt ℂ U z ∧
        deriv (fun w => U (z.1,w)) z.2 ^ k =
          (z.2-z.1.2) / (rootPolynomial z.1.1).eval z.2)
      (he : ∀ᶠ q in 𝓝 p, U (q,g q) - U (q,f q) = U (p,γ y) - U (p,γ x)) :
      SampleHistory p γ y g

end HeunSpectralTrees.Geometry
