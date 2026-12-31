module

public import HeunSpectralTrees.Periods.EndIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

/-! # Limit defining the action on a radial tail -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {w s t : ℂ} {Q : ℂ[X]}

def endLog (w : ℂ) (x : ℝ) : ℂ := -(Real.log x:ℂ)-Complex.log w

theorem endLog_exp (hw : w ≠ 0) {x : ℝ} (hx : 0 < x) :
    Complex.exp (endLog w x) = endZ w x := by
  rw [endLog,Complex.exp_sub,Complex.exp_neg,Complex.exp_log hw,
    ← Complex.ofReal_exp,Real.exp_log hx,endZ,mul_inv,div_eq_mul_inv]

theorem end_cutoff (hk : 0 < k) (hQ : Q.Monic) (hr : endRegion k Q t w)
    (hw : w ≠ 0) (hs : s ∈ closedBall t 1) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    (∫ x in (1:ℝ)..u, omegaDensity (endZ w) (endY k Q w s) x) - endLog w u =
      Complex.log w + ∫ x in u..1, endRegular k Q w s x := by
  have hm : Icc u 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left hu.1.le
  have hi : IntervalIntegrable (endRegular k Q w s) volume u 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu.2.le]
    exact (endRegular_continuous hk hr hs).mono hm
  have hj : IntervalIntegrable (fun x : ℝ => ((x⁻¹:ℝ):ℂ)) volume u 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu.2.le]
    exact Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.inv₀ fun x hx => (hu.1.trans_le hx.1).ne')
  have he : EqOn (omegaDensity (endZ w) (endY k Q w s))
      (fun x : ℝ => -(endRegular k Q w s x + ↑(x⁻¹:ℝ))) (uIcc u 1) := by
    rw [uIcc_of_le hu.2.le]
    intro x hx
    have h := hu.1.trans_le hx.1
    dsimp only
    rw [end_omega _ _ hw _ h,endRegular_eq hQ hw _ h,Complex.ofReal_inv]
    ring
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_congr he,
    intervalIntegral.integral_neg,intervalIntegral.integral_add hi hj,intervalIntegral.integral_ofReal,
    integral_inv_of_pos hu.1 zero_lt_one,one_div,Real.log_inv,Complex.ofReal_neg,endLog]
  ring

theorem end_action_limit (hk : 0 < k) (hQ : Q.Monic) (hr : endRegion k Q t w)
    (hw : w ≠ 0) (hs : s ∈ closedBall t 1) :
    Tendsto (fun u : ℝ => (∫ x in (1:ℝ)..u, omegaDensity (endZ w) (endY k Q w s) x)
      - endLog w u) (𝓝[>] 0) (𝓝 (endAction k Q w s)) := by
  have hi : IntegrableOn (endRegular k Q w s) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (endRegular_continuous hk hr hs).integrableOn_compact isCompact_Icc
  have hc := intervalIntegral.continuousOn_primitive_interval_left hi
  rw [uIcc_of_le zero_le_one] at hc
  have ht := (hc 0 (left_mem_Icc.mpr zero_le_one)).tendsto
  have hm : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 1] 0 :=
    nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)
  have h := (tendsto_const_nhds (x := Complex.log w)).add (ht.mono_left hm)
  simp only [intervalIntegral.integral_of_le zero_le_one,← restrict_Ioo_eq_restrict_Ioc] at h
  exact h.congr' ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one).mono fun _ hu => (end_cutoff hk hQ hr hw hs hu).symm)

end HeunSpectralTrees.Periods
