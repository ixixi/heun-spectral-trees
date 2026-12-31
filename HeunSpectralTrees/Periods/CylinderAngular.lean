module

public import HeunSpectralTrees.Geometry.EndExtension
public import HeunSpectralTrees.Periods.SectorChange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The positive circular arc in the terminal cylinder -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Set Geometry MeasureTheory Metric Complex
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t w : ℂ} {P G : ℂ → ℂ} {r ρ : ℝ}

def crossEnd (G : ℂ → ℂ) (w : ℂ) (x : ℝ) :=
  (G (w * phase (-x)))⁻¹

theorem angular_arc (h : EndPatch k Q t P G r ρ) (hQ : Q.Monic)
    (hw : w ∈ ball (0:ℂ) ρ) (hn : w ≠ 0) (x : ℝ) :
    crossEnd G w x ≠ 0 ∧
    endMap P (crossEnd G w x)⁻¹ = w * phase (-x) ∧
    DifferentiableAt ℝ (crossEnd G w) x ∧
    endDifferential k Q t (crossEnd G w x) * deriv (crossEnd G w) x = I := by
  let W := fun u : ℝ ↦ w * phase (-u)
  have hmem (u : ℝ) : W u ∈ ball (0:ℂ) ρ := by
    rw [mem_ball,dist_zero_right] at hw ⊢
    simpa only [W,norm_mul,phase_one,mul_one] using hw
  have h₁ := h.inverse_ne_zero (hmem x) (mul_ne_zero hn (phase_ne _))
  have h₂ (u : ℝ) : endMap P (G (W u)) = W u := (h.2.2.2 _ (hmem u)).2.1
  have hW : HasDerivAt W (-I * W x) x := by
    have hh : HasDerivAt (fun u : ℝ ↦ ((-u:ℝ):ℂ)*I) (-I) x := by
      simpa only [Pi.neg_apply,ofReal_neg,neg_mul,one_mul,ofReal_one] using
        ((hasDerivAt_id' x).neg.ofReal_comp.mul_const I)
    exact (hh.cexp.const_mul w).congr_deriv (by unfold W phase; ring)
  have hg := h.2.2.2 _ (hmem x)
  let d := deriv (G ∘ W) x
  have hD : HasDerivAt (G ∘ W) d x := (hg.1.differentiableAt.hasDerivAt.comp x hW).differentiableAt.hasDerivAt
  have hT : HasDerivAt (endMap P ∘ (G ∘ W)) (-I * W x) x :=
    hW.congr_of_eventuallyEq (Eventually.of_forall h₂)
  have hd : exp (P (G (W x))) * Geometry.endFactor k Q t (G (W x)) * d = -I * W x :=
    ((endMap_deriv hQ hg.2.2).comp x hD).unique hT
  have hv : Geometry.endFactor k Q t (G (W x)) * d = -I * G (W x) := by
    apply mul_left_cancel₀ (exp_ne_zero (P (G (W x))))
    rw [← mul_assoc,hd]
    refine (congrArg (fun b ↦ -I*b) (h₂ x).symm).trans ?_
    unfold endMap
    ring
  have hZ : HasDerivAt (crossEnd G w) (-d / G (W x)^2) x := hD.inv h₁
  refine ⟨inv_ne_zero h₁,?_,hZ.differentiableAt,?_⟩
  · rw [crossEnd,inv_inv]
    exact h₂ x
  rw [hZ.deriv,endDifferential]
  change Geometry.endFactor k Q t ((G (W x))⁻¹)⁻¹ / (G (W x))⁻¹ * (-d / G (W x)^2) = I
  rw [inv_inv]
  field_simp
  linear_combination -hv

end HeunSpectralTrees.Periods
