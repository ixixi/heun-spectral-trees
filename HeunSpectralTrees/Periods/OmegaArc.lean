module

public import HeunSpectralTrees.Periods.RayCycle
import Mathlib.Tactic.Ring

/-! # Tracking the two differentials on the same lifted arc -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t w y v b : ℂ} {z Y : ℝ → ℂ} {F G C : ℂ → ℂ}

/-- A specified value of the action at the base point and the entire
germ of the scaled eta integral, both on the very same arc. -/
def MarkedArc (k : ℕ) (Q : ℂ[X]) (t w y v b : ℂ) (C : ℂ → ℂ) (V : ℂ) : Prop :=
  ∃ z Y : ℝ → ℂ, OrdinaryArc k Q t z Y ∧ z 0 = w ∧ Y 0 = y ∧ z 1 = v ∧ Y 1 = b ∧
    (∀ᶠ s in 𝓝 t, (k:ℂ)⁻¹ * etaGerm k t z Y s = C s) ∧ actionGerm k t z Y t = V

theorem OrdinaryArc.action_base (_h : OrdinaryArc k Q t z Y) :
    actionGerm k t z Y t = ∫ x in (0:ℝ)..1, omegaDensity z Y x := by
  have he : shiftedLift k t t z Y = Y := by
    funext x
    simp [shiftedLift,shiftFactor]
  rw [action_integral,he,intervalIntegral.integral_of_le zero_le_one,
    ← restrict_Ioo_eq_restrict_Ioc,pathMeasure]

theorem OrdinaryArc.action_smooth (h : OrdinaryArc k Q t z Y) :
    ContinuousOn (omegaDensity z Y) (Icc (0:ℝ) 1) := h.continuous.2.mul h.smooth

theorem OrdinaryArc.variation (h : OrdinaryArc k Q t z Y) (hk : 2 ≤ k)
    (hc : ∀ᶠ s in 𝓝 t, (k:ℂ)⁻¹ * etaGerm k t z Y s = C s) :
    ∀ᶠ s in 𝓝 t, HasDerivAt (actionGerm k t z Y) (-C s) s := by
  obtain ⟨_,_,hd⟩ := compact_action k h.continuous.1 h.continuous.2 h.smooth
    (fun x hx => (h.regular x hx).1)
  filter_upwards [hd,h.shift hk,hc] with s hs he hc'
  rw [← hc',he.2.2,intervalIntegral.integral_of_le zero_le_one,
    ← restrict_Ioo_eq_restrict_Ioc,← neg_mul]
  exact hs

theorem primitive_congr (h : F t = G t)
    (hd : ∀ᶠ s in 𝓝 t, HasDerivAt F (C s) s ∧ HasDerivAt G (C s) s) :
    F =ᶠ[𝓝 t] G := by
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp hd
  have he : EqOn F G (ball t r) := isOpen_ball.eqOn_of_deriv_eq
    (convex_ball _ _).isPreconnected
    (fun _ hx => (hu hx).1.differentiableAt.differentiableWithinAt)
    (fun _ hx => (hu hx).2.differentiableAt.differentiableWithinAt)
    (fun _ hx => (hu hx).1.deriv.trans (hu hx).2.deriv.symm)
    (mem_ball_self hr) h
  exact mem_of_superset (ball_mem_nhds t hr) fun _ hx => he hx

end HeunSpectralTrees.Periods
