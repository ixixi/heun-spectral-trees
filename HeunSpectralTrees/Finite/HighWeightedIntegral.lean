module

public import HeunSpectralTrees.Finite.HighMeanIntegral

@[expose] public section

/-! # Weighted energy identity on the full line -/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory Filter Topology
open scoped ComplexConjugate

noncomputable section

variable {k : ℕ} (s : Mass k) (u : Levels s.profile)

theorem Mass.tail_le_total (t : ℝ) : s.R t ≤ (k:ℝ)+1 := by
  rw [← s.mass]
  exact setIntegral_le_integral s.integrable_h (ae_of_all _ fun y => (s.hh y).le)

theorem Levels.weighted_int :
    Integrable (fun t => s.R t^2*u.E t) := by
  have hi := (u.total s.dynamics s.ends).1.const_mul (((k:ℝ)+1)^2)
  have hr : Measurable s.R := s.dynamics.measurable_R
  refine hi.mono' ((hr.pow_const 2).mul u.measurable_E).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (u.E_nonneg t))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (s.hR t).le (s.tail_le_total t) _) (u.E_nonneg t)

theorem Levels.cross_int :
    Integrable (fun t => s.R t*s.h t*(‖u.m t‖^2-u.A t)) := by
  have hc : Continuous u.m := continuous_iff_continuousAt.mpr fun t => (u.dm t).continuousAt
  obtain ⟨M,hM⟩ := continuous_end_bound hc u.mb u.mt
  have hr : Measurable s.R := s.dynamics.measurable_R
  have hm := (hr.mul s.continuous_h.measurable).mul
    ((hc.norm.measurable.pow_const 2).sub u.measurable_A)
  refine (s.integrable_h.const_mul (((k:ℝ)+1)*(M^2+1))).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  have ha : ‖‖u.m t‖^2-u.A t‖ ≤ M^2+1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (u.area_pos t).le]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hM t) _) (u.area_le t)
  rw [norm_mul,Real.norm_of_nonneg (mul_nonneg (s.hR t).le (s.hh t).le),mul_right_comm _ (M^2+1)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (s.tail_le_total t) (s.hh t).le) ha
    (norm_nonneg _) (mul_nonneg (by positivity) (s.hh t).le)

def Levels.workMajor (t : ℝ) :=
  C*s.R t*(s.profile t).F*s.b t*size u.A u.E t*Real.sqrt (u.E t)

theorem Levels.work_bound (t : ℝ) :
    ‖s.R t^2*work u.m u.res t‖ ≤ u.workMajor s t := by
  have hm := (Complex.abs_re_le_norm (conj (u.m t)*u.res t))
  rw [norm_mul,RCLike.norm_conj] at hm
  have hl : 0 ≤ size u.A u.E t := Real.sqrt_nonneg _
  have hs := hm.trans (mul_le_mul (mode_size (u.E_nonneg t) (u.m_sq t))
    (u.res_le t) (norm_nonneg _) hl)
  have hσ : s.R t*(s.profile t).sigma = C*(s.profile t).F*s.b t := (s.profile t).sigma_eq
  unfold work Levels.workMajor
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans (le_of_eq ?_)
  linear_combination s.R t * size u.A u.E t * Real.sqrt (u.E t) * hσ

theorem Levels.workMajor_int : Integrable (u.workMajor s) := by
  have hr : Measurable s.R := s.dynamics.measurable_R
  have hb : Measurable s.b := s.dynamics.measurable_b
  have ha := u.measurable_A
  have he := u.measurable_E
  have hf := s.dynamics.measurable_F
  have hm : Measurable (u.workMajor s) := by
    unfold workMajor size
    fun_prop
  have hi := ((probability s.dynamics s.ends).1.add (u.total s.dynamics s.ends).1).const_mul
    (6*((k:ℝ)+1))
  refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have ht : size u.A u.E t^2 = u.A t+3/2*u.E t :=
    Real.sq_sqrt (add_nonneg (u.area_pos t).le (mul_nonneg (by norm_num) (u.E_nonneg t)))
  have ht' : size u.A u.E t * Real.sqrt (u.E t) ≤ 2*(1+u.E t) := by
    nlinarith only [ht,u.area_le t,u.E_nonneg t,Real.sq_sqrt (u.E_nonneg t),
      sq_nonneg (size u.A u.E t-Real.sqrt (u.E t))]
  have hf' := (s.profile t).hF
  have hu : (s.profile t).F ≤ 1 :=
    (((s.profile t).F_le_G.trans (s.profile t).G_le_D).trans (s.profile t).hD)
  have hl := mul_le_mul_of_nonneg_left ht' hf'.le
  have h₁ : (s.profile t).F*(size u.A u.E t*Real.sqrt (u.E t)) ≤
      2*((s.profile t).F+u.E t) := by
    linarith only [hl,mul_le_of_le_one_left (u.E_nonneg t) hu]
  have h₂ : C*s.b t*s.R t ≤ 3*((k:ℝ)+1) := by
    have h : C*s.b t ≤ 3 := by
      unfold C
      linarith only [(s.hbp t).le.trans ((s.hp' t).trans (range_order s.hk).2.2.1)]
    exact mul_le_mul h (s.tail_le_total t) (s.hR t).le (by norm_num)
  have h₃ := mul_le_mul h₂ h₁
    (mul_nonneg hf'.le (mul_nonneg (show 0 ≤ size u.A u.E t from Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))) (by positivity)
  rw [Real.norm_of_nonneg ((norm_nonneg _).trans (u.work_bound s t)),Pi.add_apply]
  unfold Levels.workMajor
  linarith only [h₃]

end
end HeunSpectralTrees.Finite.High
