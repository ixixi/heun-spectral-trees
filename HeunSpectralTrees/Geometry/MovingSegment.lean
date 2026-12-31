module

public import HeunSpectralTrees.Geometry.SlitPatch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Analytic dependence of a fixed initial segment integral -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {H : ℂ → ℂ} {F W : ℝ → ℂ} {M R : ℝ}

theorem compact_integral_analytic (hH : AnalyticAt ℂ H 0)
    (hW : ContinuousOn W (Icc 0 1)) (hF : ContinuousOn F (Icc 0 1)) :
    AnalyticAt ℂ (fun b => ∫ s in (0:ℝ)..1, F s*H (b*W s)) 0 := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hW
  have hp : 0 < C+1 := add_pos_of_nonneg_of_pos
    ((norm_nonneg _).trans (hC 0 (left_mem_Icc.mpr zero_le_one))) zero_lt_one
  obtain ⟨U,hu,ho,h₀⟩ := _root_.mem_nhds_iff.mp (small_dilation_analytic hH hp)
  have hh (b) (hb : b ∈ U) (s) (hs : s ∈ Icc (0:ℝ) 1) : AnalyticAt ℂ H (b*W s) :=
    hu hb _ (by rw [mem_ball,dist_zero_right]; exact (hC _ hs).trans_lt (lt_add_one C))
  have hc (z) (hz : z ∈ U) : ContinuousOn (fun s => F s*H (z*W s)) (Icc 0 1) :=
    hF.mul (fun s hs => (hh z hz s hs).continuousAt.comp_continuousWithinAt (f := fun x => z*W x)
      ((continuousOn_const.mul hW) s hs))
  let D := fun z s => F s * (deriv H (z*W s)*W s)
  have hd : ContinuousOn (Function.uncurry D) (U ×ˢ Icc 0 1) := by
    have hmap : MapsTo Prod.snd (U ×ˢ Icc (0:ℝ) 1) (Icc 0 1) := fun _ hp => hp.2
    have hW' := hW.comp continuous_snd.continuousOn hmap
    have hF' := hF.comp continuous_snd.continuousOn hmap
    have h₁ : ContinuousOn (fun p : ℂ × ℝ => deriv H (p.1*W p.2)) (U ×ˢ Icc 0 1) :=
      fun p hp => (hh _ hp.1 _ hp.2).deriv.continuousAt.comp_continuousWithinAt (f := fun p : ℂ × ℝ => p.1*W p.2)
        (continuous_fst.continuousOn.mul hW' p hp)
    exact hF'.mul (h₁.mul hW')
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [ho.mem_nhds h₀] with z hz
  apply (compact_integral_derivative ho hz hc hd ?_).differentiableAt
  intro b hb s hs
  have ht := (hh b hb s hs).differentiableAt.hasDerivAt.comp b ((hasDerivAt_id' b).mul_const (W s))
  rw [one_mul] at ht
  exact ht.const_mul _

end HeunSpectralTrees.Geometry
