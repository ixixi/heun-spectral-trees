module

public import HeunSpectralTrees.Finite.HighLevels

@[expose] public section

/-! # Area identity and the integrated loss before combining the estimates -/

namespace HeunSpectralTrees.Finite.High.Levels

open MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ} {s : ℝ → Profile k} (u : Levels s)

theorem area_identity (h : Dynamics s) (e : Ends s) :
    (∫ t, (s t).F*size u.A u.E t^2) =
      1-∫ t, (s t).G*(2-3/2*(s t).v)*u.E t := by
  let f := fun t => (s t).F*size u.A u.E t^2
  let g := fun t => (s t).G*(2-3/2*(s t).v)*u.E t
  have hf (t : ℝ) : 0 ≤ f t := mul_nonneg (s t).hF.le (sq_nonneg _)
  have hg (t : ℝ) : 0 ≤ g t := by
    have hv : (s t).v ≤ 1 := (div_le_one (s t).hG).mpr (s t).F_le_G
    exact mul_nonneg (mul_nonneg (s t).hG.le (by linarith)) (u.E_nonneg t)
  have hd (t : ℝ) : HasDerivAt (fun x => -(s x).G*u.A x) (f t+g t) t := by
    have hs : size u.A u.E t^2 = u.A t+3/2*u.E t :=
      Real.sq_sqrt (add_nonneg (u.area_pos t).le (mul_nonneg (by norm_num) (u.E_nonneg t)))
    have hv : (s t).G*(s t).v = (s t).F := mul_div_cancel₀ _ (s t).hG.ne'
    convert (h.dG t).neg.fun_mul (u.dA t) using 1
    unfold f g
    rw [hs,Pi.neg_apply]
    linear_combination -3/2*u.E t * hv
  obtain ⟨hi,he⟩ := nonneg_primitive hd (fun t => add_nonneg (hf t) (hg t))
    (e.G_bot.neg.mul u.Ab) (e.G_top.neg.mul u.At)
  have hiF : Integrable f := by
    refine hi.mono' ?_ (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (hf t)]; exact le_add_of_nonneg_right (hg t))
    exact (h.measurable_F.mul (((u.measurable_A.add
      (measurable_const.mul u.measurable_E)).sqrt).pow_const _)).aestronglyMeasurable
  have hiG : Integrable g := by
    have hii : Integrable (f+g) := hi
    simpa only [add_sub_cancel_left] using hii.sub hiF
  rw [integral_add hiF hiG] at he
  change (∫ t, f t) = 1 - ∫ t, g t
  linarith only [he]

theorem loss_integral (h : Dynamics s) (e : Ends s) {r : Fin 6} (hr : (constants r).HasOrder k) :
    Integrable (fun t => (s t).F*((s t).datum r hr).Lambda) ∧
    (∫ t, (s t).F*((s t).datum r hr).Lambda) = 4/27*P k - ∫ t, logDensity s t := by
  have hd (t : ℝ) : HasDerivAt (fun x => -(4/27)*(s x).p) (4/27*((s t).p^2*(s t).u)) t := by
    have dp := h.dp t
    rw [(s t).pb_eq] at dp
    convert dp.const_mul (-(4/27)) using 1
    ring
  obtain ⟨hi,he⟩ := nonneg_primitive hd
    (fun t => mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (s t).hu.le))
    (e.pBot.const_mul (-(4/27))) (e.pTop.const_mul (-(4/27)))
  have hld (t : ℝ) : (s t).F*((s t).datum r hr).Lambda =
      4/27*((s t).p^2*(s t).u)-logDensity s t := by
    have he := ((s t).datum r hr).loss
    rw [(s t).datum_F,(s t).datum_u] at he
    exact he
  simp_rw [hld]
  have hlog := (logDensity_integral h e).1
  refine ⟨hi.sub hlog,?_⟩
  rw [integral_sub hi hlog,he]
  ring

theorem loss_bound (h : Dynamics s) (e : Ends s) {r : Fin 6} (hr : (constants r).HasOrder k) :
    B*(∫ t, u.E t) ≤ B*(1/2-88/100*lambda₀) + 4/27*a₀*P k -
      a₀*(∫ t, (s t).F*((s t).datum r hr).Lambda) := by
  rw [(loss_integral h e hr).2]
  linarith only [log_tangent_scaled (u.total h e).2]

end
end HeunSpectralTrees.Finite.High.Levels
