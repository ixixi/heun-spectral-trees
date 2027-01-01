module

public import HeunSpectralTrees.Finite.HighWeightedIntegral

@[expose] public section

/-! # The integration by parts with the square of the remaining mass -/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ} (s : Mass k) (u : Levels s.profile)

theorem Levels.work_int : Integrable (fun t => s.R t^2*work u.m u.res t) := by
  have hq : Measurable (work u.m u.res) := by
    have he : work u.m u.res = fun t => deriv (fun x => ‖u.m x‖^2) t / 2 := by
      funext t
      rw [(mode_deriv (u.dm t)).deriv]
      ring
    rw [he]
    exact (measurable_deriv _).div_const _
  have hr : Measurable s.R := s.dynamics.measurable_R
  exact (u.workMajor_int s).mono' ((hr.pow_const 2).mul hq).aestronglyMeasurable
    (ae_of_all _ (u.work_bound s))

theorem Levels.weighted_energy :
    (∫ t, s.R t^2*u.E t) =
      (∫ t, s.R t*s.h t*(‖u.m t‖^2-u.A t)) - ∫ t, s.R t^2*work u.m u.res t := by
  let K := fun t => 1/2*(s.R t^2*(‖u.m t‖^2-u.A t))
  have hd (t : ℝ) : HasDerivAt K (s.R t^2*u.E t+s.R t^2*work u.m u.res t-
      s.R t*s.h t*(‖u.m t‖^2-u.A t)) t := by
    convert (((s.dR t).pow 2).fun_mul ((mode_deriv (u.dm t)).fun_sub (u.dA t))).const_mul
      (1/2) using 1
    simp only [Pi.pow_apply]
    ring
  have h₀ : Tendsto K atBot (𝓝 0) := by
    simpa [K] using ((s.R_bot.pow 2).mul ((u.mb.norm.pow 2).sub u.Ab)).const_mul (2:ℝ)⁻¹
  have h₁ : Tendsto K atTop (𝓝 0) := by
    simpa [K] using ((s.R_top.pow 2).mul ((u.mt.norm.pow 2).sub u.At)).const_mul (2:ℝ)⁻¹
  have he := integral_of_hasDerivAt_of_tendsto hd
    (((u.weighted_int s).add (u.work_int s)).sub (u.cross_int s)) h₀ h₁
  have hsum : Integrable (fun x => s.R x^2*u.E x+s.R x^2*work u.m u.res x) :=
    (u.weighted_int s).add (u.work_int s)
  rw [integral_sub hsum (u.cross_int s),
    integral_add (u.weighted_int s) (u.work_int s)] at he
  linarith only [he]

theorem Levels.weighted_le :
    (∫ t, s.R t*(s.R t-s.h t/2)*u.E t) ≤ ∫ t, u.workMajor s t := by
  let f := fun t => s.R t*(s.R t-s.h t/2)*u.E t
  have hf (t : ℝ) : 0 ≤ f t :=
    mul_nonneg (mul_nonneg (s.hR t).le
      (by linarith only [s.h_le_R t,s.hh t])) (u.E_nonneg t)
  have hr : Measurable s.R := s.dynamics.measurable_R
  have hif : Integrable f := by
    have hh := s.continuous_h.measurable
    have he := u.measurable_E
    have hm : Measurable f := by unfold f; fun_prop
    refine (u.weighted_int s).mono' hm.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (hf t)]
    unfold f
    rw [sq]
    gcongr
    · exact u.E_nonneg t
    · exact (s.hR t).le
    · exact sub_le_self _ (half_pos (s.hh t)).le
  have h (t : ℝ) : f t + s.R t*s.h t*(‖u.m t‖^2-u.A t) ≤ s.R t^2*u.E t := by
    unfold f
    linarith only [mul_le_mul_of_nonneg_left (u.m_sq t)
      (mul_nonneg (s.hR t).le (s.hh t).le)]
  have ht := integral_mono (hif.add (u.cross_int s)) (u.weighted_int s) h
  rw [integral_add' hif (u.cross_int s),u.weighted_energy s] at ht
  have hm := integral_mono (u.work_int s).neg (u.workMajor_int s)
    (fun t => (neg_le_abs _).trans (by rw [← Real.norm_eq_abs]; exact u.work_bound s t))
  simp only [Pi.neg_apply, integral_neg] at hm
  change (∫ t, f t) ≤ _
  linarith only [ht,hm]

end
end HeunSpectralTrees.Finite.High
