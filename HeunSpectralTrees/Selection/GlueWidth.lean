module

public import HeunSpectralTrees.Selection.GlueArc
import Mathlib.Tactic.FieldSimp

/-!
# The exact width from the terminal coefficients
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open scoped Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t : ℂ} {Γ : Bool → ℝ → ℂ}

def seamWidth (Γ : Bool → ℝ → ℂ) :=
  arcParam (terminalDirection (Γ false)) (terminalDirection (Γ true))

theorem AdjacentPair.width (h : AdjacentPair ξ t Γ) :
    seamWidth Γ ∈ Ioo 0 (2*π) ∧
    phase (seamWidth Γ) * terminalDirection (Γ false) = terminalDirection (Γ true) ∧
    phase (seamWidth Γ) * terminalCoefficient (Γ false) = terminalCoefficient (Γ true) := by
  have hd := natDegree_rootPolynomial ξ
  have hQ := monic_rootPolynomial ξ
  have ht (i) := ((h.ray i).terminal_directions h.pos hd hQ h.mult).1
  have hn : terminalDirection (Γ true) ≠ terminalDirection (Γ false) :=
    fun he ↦ h.injective.ne (by decide) ((h.ray true).eq_of_terminal
      (h.ray false) h.pos hd hQ h.mult he)
  obtain ⟨hh,he⟩ := arcParam_spec (ht false) (ht true) hn
  refine ⟨hh,he,?_⟩
  have hm (i) := (h.ray i).terminal_norm h.pos hd hQ h.mult
  change phase (seamWidth Γ) * terminalDirection (Γ false) = terminalDirection (Γ true) at he
  unfold terminalDirection unitDirection at he
  rw [hm false,hm true,← mul_div_assoc] at he
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr (Real.exp_pos (metricHeight k (rootPolynomial ξ) t)).ne')).mp he

theorem AdjacentPair.width_iff (h : AdjacentPair ξ t Γ) {v : ℂ} (hv : ‖v‖ = 1)
    (hn : ∀ i, v ≠ terminalDirection (Γ i)) :
    cutAngle (terminalDirection (Γ true)) v < cutAngle (terminalDirection (Γ false)) v ↔
      arcParam (terminalDirection (Γ false)) v < seamWidth Γ := by
  have hb := ((h.ray false).terminal_directions h.pos (natDegree_rootPolynomial ξ)
    (monic_rootPolynomial ξ) h.mult).1
  obtain ⟨hθ,he⟩ := arcParam_spec hb hv (hn false)
  have hne : arcParam (terminalDirection (Γ false)) v ≠ seamWidth Γ := fun heq ↦
    hn true (he.symm.trans ((congrArg (fun a ↦ phase a * terminalDirection (Γ false)) heq).trans
      h.width.2.1))
  have hh := arcParam_gap hb h.width.1 hθ hne
  rw [he,h.width.2.1] at hh
  exact hh

end HeunSpectralTrees.Selection
