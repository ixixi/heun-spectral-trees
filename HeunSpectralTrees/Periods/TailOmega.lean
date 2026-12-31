module

public import HeunSpectralTrees.Periods.TerminalPrimitive
public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The unwrapped action across the terminal bridge -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t a b : ℂ} {r R : ℝ}

theorem join_terminal_marked (hk : 2 ≤ k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : terminalRadius k Q t r) (hw : ‖a‖ < r)
    (hR : terminalRadius k Q t R) (hv : ‖b‖ < R) :
    MarkedArc k Q t a⁻¹ (endY k Q a t 1) b⁻¹ (endY k Q b t 1)
      (fun s => endC k Q a s - endC k Q b s) (endAction k Q a t - endAction k Q b t) := by
  have hk' : 0 < k := by omega
  have hmax : terminalRadius k Q t (max r R) := by
    rcases le_total r R with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  obtain ⟨h₁,h₂⟩ := tail_period hk hd ha hb hmax (hw.trans_le (le_max_left _ _))
    (hv.trans_le (le_max_right _ _))
  refine ⟨_,_,h₁,by simp [tailZ,bridge_start ha],by simp [tailY,bridge_start ha,endY],
    by simp [tailZ,bridge_end hb],by simp [tailY,bridge_end hb,endY],h₂,?_⟩

  have ha' := hw.trans_le (le_max_left r R)
  have hb' := hv.trans_le (le_max_right r R)
  obtain ⟨P,h₀,hP⟩ := hmax.omega_primitive hk'
  let L := fun x : ℝ => (1-(x:ℂ))*log a + (x:ℂ)*log b
  have hd' (x : ℝ) (hx : x ∈ uIcc 0 1) :
      HasDerivAt (fun u : ℝ => -(L u + P (bridge a b u)))
        (omegaDensity (tailZ a b) (tailY k Q t a b) x) x := by
    rw [uIcc_of_le zero_le_one] at hx
    have hn := bridge_ne a b x
    have hmem : bridge a b x ∈ ball 0 (max r R) := by
      rw [mem_ball,dist_zero_right]
      exact (bridge_norm_le ha hb hx).trans_lt (max_lt ha' hb')
    have hL : HasDerivAt L (deriv L x) x := (show DifferentiableAt ℝ L x by
      unfold L
      fun_prop).hasDerivAt
    have he : HasDerivAt (bridge a b) (bridge a b x * deriv L x) x :=
      (Complex.hasDerivAt_exp _).comp x hL
    apply (hL.add ((hP _ hmem).comp x he)).neg.congr_deriv
    rw [omegaDensity,tailY,show deriv (tailZ a b) x = _ from (he.inv hn).deriv,
      dslope_of_ne _ hn,slope_def_field,sub_zero,endFactor_zero k hQ]
    field_simp
    ring
  rw [h₁.action_base,intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
    (h₁.action_smooth.intervalIntegrable_of_Icc zero_le_one),
    endAction_value hmax hk' ha' h₀ hP,endAction_value hmax hk' hb' h₀ hP]
  simp only [L,bridge_start ha,bridge_end hb,ofReal_one,ofReal_zero]
  ring

end HeunSpectralTrees.Periods
