module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import HeunSpectralTrees.Finite.LowContacts

@[expose] public section

/-! # Polynomial motions of a star of weighted arcs

The displacement is divisible by the coordinate at the apex. Dividing
each displaced difference by the original difference removes the
moving singularities from the multiplier, including at a tip.
-/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology MeasureTheory
noncomputable section

variable {k d : ℕ}

structure Arm where
  curve : ℝ → ℂ
  weight : ℝ → ℂ
  continuous : ContinuousOn curve (Icc 0 1)
  integrable : IntegrableOn weight (Ioo 0 1)

def Arm.eval (a : Arm) (G : ℂ → ℂ) : ℂ :=
  ∫ s in Ioo (0:ℝ) 1, a.weight s * G (a.curve s)

def Arm.moment (a : Arm) (n : ℕ) : ℂ := a.eval (fun z => z^n)

def powerChord (n : ℕ) (x z : ℂ) :=
  ∑ r ∈ Finset.range (n+1), z^r * x^(n-r)

def factorAtZero (c : Fin (d+1) → ℂ) (z : ℂ) := 1 + ∑ i, c i * z^i.val

def move (c : Fin (d+1) → ℂ) (z : ℂ) := z * factorAtZero c z

def factorAtTip (c : Fin (d+1) → ℂ) (x z : ℂ) :=
  1 + ∑ i, c i * powerChord i.val x z

def speed (c : Fin (d+1) → ℂ) (z : ℂ) :=
  1 + ∑ i, c i * ((i.val:ℂ)+1) * z^i.val

def multiplier (X : Fin (k+1) → ℂ) (c : Fin (d+1) → ℂ) (z : ℂ) :=
  factorAtZero c z ^ ((k:ℂ)⁻¹) *
    ∏ j, factorAtTip c (X j) z ^ (-((k:ℂ)⁻¹))

def densityChange (X : Fin (k+1) → ℂ) (c : Fin (d+1) → ℂ) (z : ℂ) :=
  speed c z * multiplier X c z

def transported (X : Fin (k+1) → ℂ) (a : Arm) (c : Fin (d+1) → ℂ) (n : ℕ) :=
  a.eval fun z => densityChange X c z * move c z ^ n

def StarTransport (X : ℝ → Fin (k+1) → ℂ) (arms : ℝ → Fin (k+1) → Arm) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ d : ℕ,
  ∀ᶠ p : ℝ × (Fin (d+1) → ℂ) in (𝓝[Icc (0:ℝ) 1] t) ×ˢ (𝓝 0),
    (∀ j, move p.2 (X t j) = X p.1 j) →
      ∀ j n, (arms p.1 j).moment n = transported (X t) (arms t j) p.2 n

end
end HeunSpectralTrees.LowRadial
