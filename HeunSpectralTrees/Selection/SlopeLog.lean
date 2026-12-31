module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Logarithmic slope selectors

For the finite-slope lemma of Bergkvist and Rullgård we use ε = exp (−(m+1))
and divide the logarithm by log ε from the start. The limiting function is real,
so the transverse term disappears without a separate estimate on its integral.
-/

@[expose] public noncomputable section

open Filter Topology Complex
open scoped ComplexConjugate

namespace HeunSpectralTrees.Selection

variable {z a v : ℂ} {F : ℂ → ℂ}

def slopeEps (m : ℕ) : ℝ := Real.exp (-((m:ℝ)+1))

def slopeLog (m : ℕ) (z : ℂ) : ℂ :=
  -((↑((m:ℝ)+1) : ℂ)⁻¹) * Complex.log ((slopeEps m : ℂ)-z)

theorem slopeEps_pos (m : ℕ) : 0 < slopeEps m := Real.exp_pos _

theorem slopeLog_zero (m : ℕ) : slopeLog m 0 = 1 := by
  rw [slopeLog, sub_zero, ← Complex.ofReal_log (slopeEps_pos m).le, slopeEps,
    Real.log_exp, ofReal_neg, neg_mul_neg]
  exact inv_mul_cancel₀ (ofReal_ne_zero.mpr (by positivity))

theorem tendsto_slopeEps : Tendsto slopeEps atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ ↦ (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr ht)

theorem slopeLog_slit (m : ℕ) (hz : z.re ≤ 0) :
    (slopeEps m : ℂ)-z ∈ slitPlane := by
  left
  rw [sub_re, ofReal_re]
  exact sub_pos.mpr (hz.trans_lt (slopeEps_pos m))

theorem tendsto_slopeLog (hz : z.re ≤ 0) :
    Tendsto (fun m ↦ slopeLog m z) atTop (𝓝 (if z = 0 then 1 else 0)) := by
  by_cases h : z = 0
  · simp [h,slopeLog_zero]
  rw [ite_eq_right h]
  have hcut : (0:ℂ) - z ∈ slitPlane := by
    rcases hz.eq_or_lt with he|ht
    · right
      simp only [zero_sub,neg_im,neg_ne_zero]
      exact fun hi ↦ h (Complex.ext he hi)
    · left; simpa using ht
  have hl := ((Complex.hasDerivAt_log hcut).continuousAt.tendsto).comp
    ((Complex.continuous_ofReal.tendsto _ |>.comp tendsto_slopeEps).sub
      (tendsto_const_nhds (x := z)))
  have ht : Tendsto (fun m : ℕ ↦ (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hi := Complex.continuous_ofReal.tendsto _ |>.comp (tendsto_inv_atTop_zero.comp ht)
  simpa only [Function.comp_def,ofReal_inv,ofReal_zero,neg_zero,zero_mul] using! hi.neg.mul hl

/-- Twice the antiholomorphic derivative, in the direction v. -/
def barDiff (F : ℂ → ℂ) (z v : ℂ) : ℂ :=
  fderiv ℝ F z v + I * fderiv ℝ F z (I*v)

theorem barDiff_direction (F : ℂ → ℂ) (z v : ℂ) :
    barDiff F z v = conj v * barDiff F z 1 := by
  let L := fderiv ℝ F z
  have h (u : ℂ) : L u = u.re * L 1 + u.im * L I := by
    have hu : u = u.re • (1:ℂ) + u.im • I := by
      simp only [real_smul, mul_one, re_add_im]
    calc
      _ = L (u.re • (1:ℂ) + u.im • I) := congrArg L hu
      _ = _ := by rw [map_add,map_smul,map_smul,real_smul,real_smul]
  change L v + I * L (I*v) = conj v * (L 1 + I * L (I*1))
  rw [h v,h (I*v), mul_one, mul_re, mul_im, I_re, I_im]
  have hv : conj v = (v.re:ℂ) - v.im * I := by rw [← re_add_im (conj v)]; simp [sub_eq_add_neg]
  rw [hv]
  push_cast
  ring_nf
  rw [I_sq]
  ring

theorem slopeLog_barDiff (m : ℕ) (hd : DifferentiableAt ℝ F z)
    (hF : (v * (F z - a)).re ≤ 0) :
    barDiff (fun y ↦ slopeLog m (v * (F y-a))) z v =
      (↑((m:ℝ)+1) : ℂ)⁻¹ * ((slopeEps m:ℂ)-v*(F z-a))⁻¹ *
        normSq v * barDiff F z 1 := by
  have ht := ((hd.hasFDerivAt.sub_const a).const_mul v).const_sub (slopeEps m:ℂ)
  have hl := ((Complex.hasDerivAt_log (slopeLog_slit m hF)).comp_hasFDerivAt z ht).const_mul
    (-((↑((m:ℝ)+1) : ℂ)⁻¹))
  have hDir := barDiff_direction F z v
  rw [← mul_conj, mul_assoc (_*_ ) (v * conj v), mul_assoc v, ← hDir]
  unfold barDiff slopeLog
  simp only [Function.comp_apply] at hl
  rw [hl.fderiv]
  simp only [smul_apply, neg_apply, smul_eq_mul]
  ring

theorem slopeLog_barDiff_nonneg (m : ℕ) (hd : DifferentiableAt ℝ F z)
    (hF : (v * (F z - a)).re ≤ 0)
    {b : ℝ} (hb : 0 ≤ b) (hbar : barDiff F z 1 = b) :
    0 ≤ (barDiff (fun y ↦ slopeLog m (v * (F y-a))) z v).re := by
  rw [slopeLog_barDiff m hd hF,hbar]
  have hpos : 0 < ((slopeEps m:ℂ)-v*(F z-a)).re := by
    rw [sub_re,ofReal_re]
    exact sub_pos.mpr (hF.trans_lt (slopeEps_pos m))
  rw [← ofReal_inv]
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero,inv_re]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (div_nonneg hpos.le (normSq_nonneg _))) (normSq_nonneg _)) hb

end HeunSpectralTrees.Selection
