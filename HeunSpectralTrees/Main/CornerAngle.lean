module

public import HeunSpectralTrees.Main.MarkOrientation
public import HeunSpectralTrees.Main.CornerGerm
public import HeunSpectralTrees.Periods.Slice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reading the consecutive pairs by terminal angles -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Periods Complex Filter Set Transfer Selection Polynomial
open scoped Topology Real

def gapAngle (x y : ℂ) : ℝ := π + (-(y/x)).arg

theorem unit_phase {u : ℂ} (hu : ‖u‖ = 1) : phase u.arg = u := by
  rw [phase_arg (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)),unitDirection,
    hu,ofReal_one,div_one]

theorem gapAngle_phase {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase (gapAngle x y) = y/x := by
  rw [gapAngle,phase_add,phase_pi,unit_phase (by simp [hx,hy]),neg_one_mul,neg_neg]

theorem advance_angle {x y : ℂ} {a : ℝ} (hx : x = phase a) (hy : ‖y‖ = 1) :
    y = phase (a+gapAngle x y) := by
  subst x
  rw [phase_add,gapAngle_phase (phase_one _) hy,mul_div_cancel₀ _ (phase_ne _)]

theorem gapAngle_bounds {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) :
    gapAngle x y ∈ Ioo 0 (2*π) := by
  have h₀ : 0 < gapAngle x y := by unfold gapAngle; linarith [neg_pi_lt_arg (-(y/x))]
  refine ⟨h₀,?_⟩
  by_contra! hh
  have h : gapAngle x y = 2*π := le_antisymm
    (by unfold gapAngle;linarith [arg_le_pi (-(y/x))]) hh
  have he := advance_angle (unit_phase hx).symm hy
  rw [h,Energy.phase_turn,unit_phase hx] at he
  exact hne he.symm

theorem gapAngle_injective {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h : gapAngle x y = gapAngle x z) : y = z := by
  have h₁ := advance_angle (unit_phase hx).symm hy
  have h₂ := advance_angle (unit_phase hx).symm hz
  rw [h] at h₁
  exact h₁.trans h₂.symm

theorem signedArea_swap (x y z : ℂ) : signedArea x z y = -signedArea x y z := by
  simp only [signedArea,mul_im,conj_re,conj_im]
  ring

abbrev LocalRay (k : ℕ) (Q : ℂ[X]) (t : ℂ) := {γ // IsShortestRay k Q t γ}

def exitAngle {k : ℕ} {Q : ℂ[X]} {t : ℂ} (i j : LocalRay k Q t) : ℝ :=
  gapAngle (terminalDirection i.val) (terminalDirection j.val)
end HeunSpectralTrees.Planar
