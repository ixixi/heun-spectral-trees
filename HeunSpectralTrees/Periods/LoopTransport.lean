module

public import HeunSpectralTrees.Periods.TipLoop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The regular primitive along a moving lift of the loop -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {t s : ℂ} {z u : ℝ → ℂ} {F P : ℂ → ℂ} {r x : ℝ}

theorem loop_shift_power (hk : 0 < k) (hn : z x-t ≠ 0) (hp : u x^k = z x-t) :
    shiftedLift k t s z u x ^ k = z x-s := by
  rw [shiftedLift,mul_pow,hp,Complex.cpow_nat_inv_pow _ hk.ne',← shift_gap s hn]

theorem loop_shift_diff (k : ℕ) (hz : DifferentiableAt ℝ z x) (hu : DifferentiableAt ℝ u x)
    (hn : z x-t ≠ 0) (he : shiftFactor t s z x ∈ Complex.slitPlane) :
    DifferentiableAt ℝ (shiftedLift k t s z u) x := by
  have hd : DifferentiableAt ℝ (shiftFactor t s z) x := (differentiableAt_const _).sub
    ((differentiableAt_const _).mul ((hz.sub (differentiableAt_const _)).inv hn))
  have hc : DifferentiableAt ℂ (fun p : ℂ => p ^ (k:ℂ)⁻¹) (shiftFactor t s z x) :=
    differentiableAt_id.cpow_const he
  exact hu.mul ((hc.restrictScalars ℝ).comp x hd)

theorem loop_primitive_derivative (hk : 0 < k) (hz : DifferentiableAt ℝ z x)
    (hu : DifferentiableAt ℝ u x) (hp : ∀ᶠ a in 𝓝 x, u a ^ k = z a-s)
    (hn : z x-s ≠ 0) (hr : ‖u x‖ < r)
    (hP : ∀ v ∈ ball (0:ℂ) r, HasDerivAt P (startEta k s F v) v) :
    HasDerivAt (fun a => P (u a)) ((k:ℂ)⁻¹ *
      pathDensity s z (fun a => u a * F (z a)) x) x := by
  have he := hp.self_of_nhds
  have hv : u x ≠ 0 := by
    intro e
    exact hn (by rw [← he,e,zero_pow hk.ne'])
  have hd : (k:ℂ) * u x^(k-1) * deriv u x = deriv z x :=
    (hu.hasDerivAt.fun_pow k).unique ((hz.hasDerivAt.sub_const s).congr_of_eventuallyEq hp)
  have hk' := Nat.cast_ne_zero (R := ℂ) |>.mpr hk.ne'
  have h := (hP (u x) (by rwa [mem_ball,dist_zero_right])).comp x hu.hasDerivAt
  apply h.congr_deriv
  rw [startEta,he,add_sub_cancel,pathDensity,← hd,← he,
    show u x^k = u x^(k-1)*u x by rw [← pow_succ,Nat.sub_add_cancel hk]]
  field_simp

theorem loop_primitive_integral (hk : 0 < k)
    (hz : ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ z x)
    (hu : ∀ x ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ u x)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, u x ^ k = z x-s)
    (hn : ∀ x ∈ Ioo (0:ℝ) 1, z x-s ≠ 0)
    (hr : ∀ x ∈ Icc (0:ℝ) 1, ‖u x‖ < r)
    (hP : ∀ v ∈ ball (0:ℂ) r, HasDerivAt P (startEta k s F v) v)
    (hi : Integrable (pathDensity s z (fun a => u a * F (z a))) pathMeasure) :
    (k:ℂ)⁻¹ * (∫ x, pathDensity s z (fun a => u a * F (z a)) x ∂pathMeasure) =
      P (u 1)-P (u 0) := by
  let D := fun x => (k:ℂ)⁻¹ * pathDensity s z (fun a => u a * F (z a)) x
  have hD : IntervalIntegrable D volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,IntegrableOn,
      ← restrict_Ioo_eq_restrict_Ioc]
    exact hi.const_mul _
  have hder (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun x => P (u x)) (D x) x :=
    loop_primitive_derivative hk (hz x hx) (hu x (Ioo_subset_Icc_self hx))
      ((show ∀ᶠ a in 𝓝 x, a ∈ Ioo (0:ℝ) 1 from isOpen_Ioo.mem_nhds hx).mono
        (fun a ha => hp a (Ioo_subset_Icc_self ha))) (hn x hx) (hr x (Ioo_subset_Icc_self hx)) hP
  have hc (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ContinuousAt (fun x => P (u x)) x :=
    (hP _ (by rw [mem_ball,dist_zero_right]; exact hr x hx)).continuousAt.comp'
      (f := u) (hu x hx).continuousAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hder hD
    ((hc 0 (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left nhdsWithin_le_nhds)
    ((hc 1 (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_of_le zero_le_one,← restrict_Ioo_eq_restrict_Ioc] at h
  rw [← integral_const_mul]
  exact h

end HeunSpectralTrees.Periods
