module

public import HeunSpectralTrees.Main.CornerCycle
public import HeunSpectralTrees.Geometry.DirectionLabels
public import HeunSpectralTrees.Geometry.CircularOrder
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-! # Simultaneous cyclic lifts of the starting and terminal ray directions -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Complex Filter Set Polynomial
open scoped Topology Real
variable {k d : ℕ} {Q : ℂ[X]} {ξ : ℂ}
    {Γ : Fin d ≃ LocalRay k Q ξ} {α β : ℕ → ℝ}

def TurnOrder (d : ℕ) (α : ℕ → ℝ) : Prop :=
  StrictMonoOn (turnLift d α) (Icc 0 d)

structure TipOrder (k : ℕ) (Q : ℂ[X]) (ξ : ℂ) (d : ℕ)
    (Γ : Fin d ≃ LocalRay k Q ξ) (α β : ℕ → ℝ) : Prop where
  positive : 0 < d
  departures : TurnOrder d α
  arrivals : TurnOrder d β
  initial : ∀ i : Fin d, phase (2*π*turnLift d α i.val) = initialDirection ξ (Γ i).val
  terminal : ∀ i : Fin d, phase (2*π*turnLift d β i.val) = terminalDirection (Γ i).val

theorem TurnOrder.step (h : TurnOrder d α) (i : Fin d) :
    0 < turnLift d α (i.val+1) - turnLift d α i.val :=
  sub_pos.mpr (h ⟨Nat.zero_le _,i.isLt.le⟩ ⟨Nat.zero_le _,i.isLt⟩ (Nat.lt_succ_self _))

theorem turn_wrap (hd : 0 < d) (α : ℕ → ℝ) :
    turnLift d α d = turnLift d α 0 + 1 := by simp [turnLift,hd]

def TipNearest (k : ℕ) (Q : ℂ[X]) (ξ v : ℂ) (γ : ℝ → ℂ) (a : ℝ) : Prop :=
  IsShortestRay k Q ξ γ ∧ a ∈ Icc (-π) π ∧ initialDirection ξ γ = v * phase a ∧
    ∀ δ, IsShortestRay k Q ξ δ → ∀ b ∈ Icc (-π) π,
      initialDirection ξ δ = v * phase b → |a| ≤ |b|

def tipMiddle (α : ℕ → ℝ) (i : Fin d) : ℝ :=
  π * (turnLift d α i.val + turnLift d α (i.val+1))

def tipRadius (α : ℕ → ℝ) (i : Fin d) : ℝ :=
  π * (turnLift d α (i.val+1) - turnLift d α i.val)

theorem turn_next_phase (α : ℕ → ℝ) (i : Fin d) :
    phase (2*π*turnLift d α (i.val+1)) = phase (2*π*turnLift d α (nextFin i).val) := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  by_cases h : i.val+1 < d
  · simp [nextFin,h]
  · suffices phase (2*π*(α 0+1)) = phase (2*π*α 0) by simpa [nextFin,h,turnLift,hd] using this
    rw [mul_add,mul_one,phase_add,show phase (2*π) = 1 by simp [phase],mul_one]

theorem TipOrder.initial_next (h : TipOrder k Q ξ d Γ α β) (i : Fin d) :
    phase (2*π*turnLift d α (i.val+1)) = initialDirection ξ (Γ (nextFin i)).val :=
  (turn_next_phase α i).trans (h.initial _)

theorem TipOrder.terminal_next (h : TipOrder k Q ξ d Γ α β) (i : Fin d) :
    phase (2*π*turnLift d β (i.val+1)) = terminalDirection (Γ (nextFin i)).val :=
  (turn_next_phase β i).trans (h.terminal _)

end HeunSpectralTrees.Planar
