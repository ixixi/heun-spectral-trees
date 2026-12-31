module

public import HeunSpectralTrees.Geometry.TipIdentify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ordering the two actual rays by their exponentials -/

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

theorem RootInput.tied_pair (H : RootInput k m Q P ξ) (h : TipPairAt k Q ξ f g b)
    (ht : IsTie k Q (ξ+b)) :
    ∃ γ δ, IsShortestRay k Q (ξ+b) γ ∧ IsShortestRay k Q (ξ+b) δ ∧ γ ≠ δ ∧
      Complex.exp (f b) = terminalCoefficient γ ∧ Complex.exp (g b) = terminalCoefficient δ ∧
      ∀ η, IsShortestRay k Q (ξ+b) η → η = γ ∨ η = δ := by
  obtain ⟨γ,δ,hγ,hδ,hne⟩ := ht
  have hu {γ δ} (hγ : IsShortestRay k Q (ξ+b) γ) (hδ : IsShortestRay k Q (ξ+b) δ)
      {e : ℂ} (h₁ : e = terminalCoefficient γ) (h₂ : e = terminalCoefficient δ) : γ = δ :=
    hγ.eq_of_terminal hδ H.hk H.hd H.hQ H.hM (congrArg unitDirection (h₁.symm.trans h₂))
  have he {γ δ} (hγ : IsShortestRay k Q (ξ+b) γ) (hδ : IsShortestRay k Q (ξ+b) δ)
      (h₁ : Complex.exp (f b) = terminalCoefficient γ) (h₂ : Complex.exp (g b) = terminalCoefficient δ)
      (η) (hη : IsShortestRay k Q (ξ+b) η) : η = γ ∨ η = δ :=
    (h.winners _ hη).imp (fun e => hu hη hγ e h₁) (fun e => hu hη hδ e h₂)
  rcases h.winners _ hγ with h₁|h₁ <;> rcases h.winners _ hδ with h₂|h₂
  · exact (hne (hu hγ hδ h₁ h₂)).elim
  · exact ⟨γ,δ,hγ,hδ,hne,h₁,h₂,he hγ hδ h₁ h₂⟩
  · exact ⟨δ,γ,hδ,hγ,hne.symm,h₂,h₁,he hδ hγ h₂ h₁⟩
  · exact (hne (hu hγ hδ h₁ h₂)).elim

theorem RootInput.tied_equal (H : RootInput k m Q P ξ) (h : TipPairAt k Q ξ f g b)
    (ht : IsTie k Q (ξ+b)) : (f b-g b).re = 0 := by
  obtain ⟨γ,δ,hγ,hδ,_,h₁,h₂,_⟩ := H.tied_pair h ht
  rw [Complex.sub_re,terminal_real hγ H.hk H.hd H.hQ H.hM h₁,
    terminal_real hδ H.hk H.hd H.hQ H.hM h₂,sub_self]

theorem RootInput.tied_oriented (H : RootInput k m Q P ξ) (hk : 1 < k)
    (h : ∀ᶠ z in 𝓝 b, TipPairAt k Q ξ f g z) (ht : IsTie k Q (ξ+b))
    (hv : ((deriv f b - deriv g b)*v).im < 0) :
    ∃ γ δ, OrientedPair k Q (ξ+b) v γ δ ∧
      Complex.exp (f b) = terminalCoefficient γ ∧ Complex.exp (g b) = terminalCoefficient δ := by
  have h₀ := h.self_of_nhds
  obtain ⟨γ,δ,hγ,hδ,hn,h₁,h₂,he⟩ := H.tied_pair h₀ ht
  have hd₁ := H.moment_of_winner hk hn hγ hδ he h₂ h₀.regular h₀.analytic_first h₀.analytic_second
    (h.mono fun _ hx => hx.winners)
  have hd₂ := H.moment_of_winner hk hn.symm hδ hγ (fun η hη => (he η hη).symm) h₁ h₀.regular
    h₀.analytic_second h₀.analytic_first (h.mono fun _ hx => hx.swap)
  refine ⟨γ,δ,⟨h₀.regular,hγ,hδ,he,?_⟩,h₁,h₂⟩
  rw [hd₁,hd₂,← mul_sub,← div_eq_inv_mul] at hv
  exact hv

end HeunSpectralTrees.Geometry
