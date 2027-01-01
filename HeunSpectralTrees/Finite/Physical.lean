module

public import HeunSpectralTrees.Selection.GlueWidth
public import HeunSpectralTrees.Finite.HighChartEnds
public import HeunSpectralTrees.Finite.HighHalfClosure

@[expose] public section

/-! # Physical charts for the sector cut out by two adjacent rays -/

namespace HeunSpectralTrees.Finite

open Selection High.Strip Set Filter Topology Real
open scoped ComplexConjugate

noncomputable section

def axisLength (k : ℕ) (L : ℝ) := L/(2*sin (π/k))

def sectorRadius (k : ℕ) (L : ℝ) := L*k/(2*π)

def sectorTip (k : ℕ) (L : ℝ) : ℂ :=
  ↑(axisLength k L)*Complex.exp ((↑(π/k:ℝ):ℂ)*Complex.I)

structure OpenHalf (k : ℕ) (T : ℂ) (V : Set ℂ) (A : ℂ → ℂ) (Ω : Set ℂ) : Prop where
  reg : DifferentiableOn ℂ A V
  closed : ContinuousOn A (closure V)
  inj : InjOn A (closure V)
  maps : MapsTo A V Ω
  edge : ∀ t ∈ Ioo (0:ℝ) 1, ∃ U : ℂ → ℂ,
    AnalyticAt ℂ U ((t:ℂ)*T) ∧ deriv U ((t:ℂ)*T) ≠ 0 ∧
      ∀ᶠ z in 𝓝 ((t:ℂ)*T), z ∈ closure V → U z = A z
  ends : Models k (closure V \ {0}) A

structure OneSector (k : ℕ) (L : ℝ) (Γ : Bool → ℝ → ℂ) where
  A : ℂ → ℂ
  B : ℂ → ℂ
  first : OpenHalf k (sectorTip k L) (H k (sectorRadius k L)) A (pairSector Γ)
  second : OpenHalf k (conj (sectorTip k L)) (conj '' H k (sectorRadius k L)) B (pairSector Γ)
  lower : ∀ s : ℝ, 0 ≤ s → A s = Γ false s
  upper : ∀ s : ℝ, 0 ≤ s → B s = Γ true s
  axis : ∀ t ∈ Icc (0:ℝ) 1, A ((t:ℂ)*sectorTip k L) = B ((t:ℂ)*conj (sectorTip k L))
  roof : ∀ u : ℝ, 0 ≤ u → A (sectorTip k L+u) = B (conj (sectorTip k L)+u)
  separate₁ : ∀ a ∈ H k (sectorRadius k L),
    ∀ w ∈ closure (conj '' H k (sectorRadius k L)), B w ≠ A a
  separate₂ : ∀ a ∈ conj '' H k (sectorRadius k L),
    ∀ w ∈ closure (H k (sectorRadius k L)), A w ≠ B a

def AdjacentCharts (k : ℕ) : Prop :=
  ∀ ξ : Fin (k+1) → ℂ, ∀ Γ : Bool → ℝ → ℂ, AdjacentPair ξ 0 Γ →
    Nonempty (OneSector k (seamWidth Γ) Γ)

end
end HeunSpectralTrees.Finite
