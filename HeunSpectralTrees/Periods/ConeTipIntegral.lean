module

public import HeunSpectralTrees.Periods.ConePath

/-! # Evaluation of the moving tip integral in an arbitrary valid cone chart -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {s w : ℂ} {Q : ℂ[X]} {U : ℂ × ℂ → ℂ} {F G : ℂ → ℂ}

theorem cone_tip_integral (hk : 0 < k) (hw : w ≠ s) (hG : G s^k = w-s)
    (hu : ∀ x ∈ Icc (0:ℝ) 1, AnalyticAt ℂ U (s,tipZ k w s x) ∧
      coneIdentity k Q U (s,tipZ k w s x) ∧ dz U (s,tipZ k w s x) ≠ 0)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, AnalyticAt ℂ F (tipZ k w s x) ∧
      Q.eval (tipZ k w s x)*F (tipZ k w s x)^k = 1) :
    tipAction k w G F s =
      flatPrimitive k (U (s,w)) (dz U (s,w)) (tipY k w G F s 1) := by
  let z := tipZ k w s
  let y := tipY k w G F s
  let A := coneAlong k U s z y
  have hz (x : ℝ) : DifferentiableAt ℝ z x := (tipZ_derivative k w s x).differentiableAt
  have hy (x) (hx : x ∈ Icc (0:ℝ) 1) : DifferentiableAt ℝ y x := by
    have hd := (hf x hx).1.differentiableAt.hasDerivAt.comp x (hz x).hasDerivAt
    exact ((hasDerivAt_id' x).ofReal_comp.differentiableAt.mul_const _).mul hd.differentiableAt
  have hc (x) (hx : x ∈ Icc (0:ℝ) 1) : ContinuousAt A x :=
    (coneAlong_diff (hu _ hx).2.2 (hu _ hx).1 (hz x) (hy x hx) k).continuousAt
  have hn (x) (hx : x ∈ Icc (0:ℝ) 1) : Q.eval (z x) ≠ 0 :=
    left_ne_zero_of_mul ((hf x hx).2.trans_ne one_ne_zero)
  have hd (x) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt A (omegaDensity z y x) x := by
    have hx' := Ioo_subset_Icc_self hx
    have he : z x ≠ s := by
      apply sub_ne_zero.mp
      rw [show z x = tipZ k w s x from rfl,tipZ,add_sub_cancel_left]
      exact mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr hx.1.ne')) (sub_ne_zero.mpr hw)
    apply coneAlong_deriv hk he (hn _ hx') (hu _ hx').2.2 (hu _ hx').1 (hz x) (hy x hx')
    · filter_upwards [Icc_mem_nhds hx.1 hx.2] with a ha
      exact (hu _ ha).2.1
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with a ha
    rw [eq_div_iff (hn _ ha),mul_comm]
    exact tip_cover k Q a hG (hf _ ha).2
  have hi : IntervalIntegrable (omegaDensity z y) volume 0 1 := by
    have he : omegaDensity z y = tipOmega k w G F s := funext (tip_omega hk w s G F)
    rw [he]
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    intro x hx
    exact ((show ContinuousAt (fun u : ℝ => (k:ℂ)*(u:ℂ)^k*(w-s)*G s) x by fun_prop).mul
      ((hf _ hx).1.continuousAt.comp' (f := z) (hz x).continuousAt)).continuousWithinAt
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd hi
    ((hc _ (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left nhdsWithin_le_nhds)
    ((hc _ (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left nhdsWithin_le_nhds)
  have h₂ : A 0 = 0 := by simp [A,coneAlong,z,y,tipY,flatPrimitive]
  have h₃ : z 1 = w := by simp [z,tipZ]
  rw [h₂,sub_zero,intervalIntegral.integral_of_le zero_le_one,← restrict_Ioo_eq_restrict_Ioc] at h₁
  unfold A coneAlong at h₁
  rw [h₃] at h₁
  exact h₁

end HeunSpectralTrees.Periods
