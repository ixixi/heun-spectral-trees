module

public import HeunSpectralTrees.Finite.HighFromLevels

@[expose] public section

/-! # Converting the phase and mean estimates to the common density -/

namespace HeunSpectralTrees.Finite.High

open scoped Real

noncomputable section

variable {k : ℕ} {r : Fin 6}

theorem Profile.b_eq (s : Profile k) : s.p*(1-s.u) = s.b := by
  unfold u
  have := s.hp
  field_simp
  ring

theorem Profile.drift_le (s : Profile k) (hr : (constants r).HasOrder k) :
    s.R*π*s.p*s.u*(1-s.u)*(s.datum r hr).U ≤ s.F*(s.datum r hr).L := by
  have hb := mul_le_mul_of_nonneg_right hatπ_bound
    (mul_nonneg (mul_nonneg s.hF.le s.hb.le) (s.datum r hr).U_pos.le)
  rw [Datum.L,s.datum_b]
  rw [← s.b_eq] at hb ⊢
  unfold F at hb ⊢
  linarith only [hb]

theorem Profile.mean_eq (s : Profile k) (hr : (constants r).HasOrder k) :
    s.D*s.sigma = s.F*(s.datum r hr).M := by
  have ht : s.D*s.p = s.R*(s.datum r hr).t := by
    rw [← s.datum_R r hr,Datum.R,div_mul_cancel₀ _ (s.datum r hr).bounds.ht.ne']
    rfl
  rw [Datum.M,s.datum_u]
  unfold F sigma
  linarith only [congrArg (fun z => C*s.u*(1-s.u)*z) ht]

theorem velocity_bound {s : ℝ → Profile k} (u : Levels s) (t : ℝ)
    (hr : (constants r).HasOrder k) {d w : ℂ}
    (hd : ‖d‖ ≤ (s t).R*π*(s t).p*(s t).u*(1-(s t).u)*((s t).datum r hr).U)
    (hw : ‖w‖ ≤ (s t).R*((s t).datum r hr).V) :
    ‖-Complex.I*u.m t*d + u.res t*w‖ ≤
      (s t).F*((s t).datum r hr).L*Real.sqrt (u.A t+u.E t/2) +
      C*(s t).F*(s t).b*((s t).datum r hr).V*Real.sqrt (u.E t) := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,mul_comm]
    exact mul_le_mul (hd.trans ((s t).drift_le hr)) (Real.le_sqrt_of_sq_le (u.m_sq t))
      (norm_nonneg _) ((norm_nonneg d).trans (hd.trans ((s t).drift_le hr)))
  · rw [norm_mul,← (s t).sigma_eq]
    have hm := mul_le_mul (u.res_le t) hw (norm_nonneg _)
      ((norm_nonneg _).trans (u.res_le t))
    linarith only [hm]

theorem mean_bound (s : Profile k) (hr : (constants r).HasOrder k)
    {p A E : ℝ} {f : ℂ} (hp : |p| ≤ s.D)
    (hf : ‖f‖ ≤ s.sigma*Real.sqrt (8/13*A+64/39*E)) :
    ‖(p:ℂ)*f‖ ≤ s.F*(s.datum r hr).M*Real.sqrt (8/13*A+64/39*E) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← s.mean_eq hr,mul_assoc]
  exact mul_le_mul hp hf (norm_nonneg _) ((abs_nonneg p).trans hp)

end
end HeunSpectralTrees.Finite.High
