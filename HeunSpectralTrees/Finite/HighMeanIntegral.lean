module

public import HeunSpectralTrees.Finite.HighPair

@[expose] public section

/-! # The estimate for the mean mode by itself -/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory Set Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {s : ℝ → Profile k} {u : Levels x.mass.profile}

theorem continuous_end_bound {g : ℝ → ℂ} {a b : ℂ} (hc : Continuous g)
    (h₀ : Tendsto g atBot (𝓝 a)) (h₁ : Tendsto g atTop (𝓝 b)) :
    ∃ M : ℝ, ∀ t, ‖g t‖ ≤ M := by
  obtain ⟨A,hA⟩ := eventually_atBot.1 (h₀.norm.eventually (gt_mem_nhds (lt_add_one _)))
  obtain ⟨B,hB⟩ := eventually_atTop.1 (h₁.norm.eventually (gt_mem_nhds (lt_add_one _)))
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := A) (b := B)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max L (max (‖a‖+1) (‖b‖+1)),fun t => ?_⟩
  rcases le_total t A with h|h
  · exact (hA t h).le.trans (le_max_of_le_right (le_max_left _ _))
  rcases le_total B t with h'|h'
  · exact (hB t h').le.trans (le_max_of_le_right (le_max_right _ _))
  exact (hL t ⟨h,h'⟩).trans (le_max_left _ _)

def Levels.meanDensity (U : Levels s) (t : ℝ) :=
  (s t).D*(s t).sigma*Real.sqrt (8/13*U.A t+64/39*U.E t)

theorem Levels.mean_integrable (U : Levels s) (h : Dynamics s) (e : Ends s)
    {r : Fin 6} (hr : (constants r).HasOrder k) : Integrable U.meanDensity := by
  have hi := ((probability h e).1.add (U.total h e).1).const_mul 12
  have hm := h.measurable_u
  have hp := h.measurable_p
  have hH := h.measurable_H
  have hR := h.measurable_R
  have hA := U.measurable_A
  have hE := U.measurable_E
  have hmeas : Measurable U.meanDensity := by
    unfold meanDensity Profile.sigma Profile.D
    fun_prop
  refine hi.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  let z := (s t).datum r hr
  have hp' := z.dom.hp'.trans (range_order z.dom.hk).2.2.1
  have hq := mul_le_of_le_one_right z.dom.hp.le (range_order z.dom.hk).2.1
  have ht : z.t ≤ 3 := by unfold Datum.t invN; linarith only [hp',hq,z.bounds.hρ']
  have hM : z.M ≤ 6 := by
    have h' := mul_le_of_le_one_left z.bounds.ht.le (sub_le_self 1 z.bounds.hu.le)
    unfold Datum.M C
    linarith only [ht,h']
  have hs : Real.sqrt (8/13*U.A t+64/39*U.E t) ≤ 2+2*U.E t := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith [U.E_nonneg t],?_⟩
    nlinarith only [U.area_le t,U.E_nonneg t,sq_nonneg (U.E t)]
  have hL := mul_le_mul_of_nonneg_left (mul_le_mul hM hs (Real.sqrt_nonneg _)
    (by norm_num)) (s t).hF.le
  have hf := mul_le_of_le_one_left (U.E_nonneg t)
    (((s t).F_le_G.trans (s t).G_le_D).trans (show (s t).D ≤ 1 from (s t).hD))
  unfold meanDensity
  rw [(s t).mean_eq hr, Real.norm_of_nonneg (mul_nonneg
    (mul_nonneg (s t).hF.le z.M_nonneg) (Real.sqrt_nonneg _)), Pi.add_apply]
  change (s t).F*z.M*_ ≤ 12*((s t).F + U.E t)
  linarith only [hL,hf]

theorem MeanMode.charge_int (g : MeanMode u) (j : Fin (k+1)) :
    Integrable (fun t => (x.weight j t:ℂ)*g.g t) := by
  have hc : Continuous g.g := continuous_iff_continuousAt.mpr fun t => (g.dg t).continuousAt
  obtain ⟨M,hM⟩ := continuous_end_bound hc g.bot g.top
  have hw : Continuous (fun t => (x.weight j t:ℂ)) :=
    Complex.continuous_ofReal.comp (x.weight_cont j)
  refine ((x.weight_int j).mul_const M).mono' (hw.mul hc).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (x.weight_pos j t).le]
  exact mul_le_mul_of_nonneg_left (hM t) (x.weight_pos j t).le

theorem MeanMode.estimate (g : MeanMode u) (j l : Fin (k+1)) {p q : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    {r : Fin 6} (hr : (constants r).HasOrder k) :
    ‖∫ t, (↑(p*x.weight j t-q*x.weight l t):ℂ)*g.g t‖ ≤ ∫ t, u.meanDensity t := by
  let c := fun t => p*x.convolution j t-q*x.convolution l t
  let f := fun t => (↑(p*x.weight j t-q*x.weight l t):ℂ)*g.g t
  let d := fun t => (c t:ℂ)*g.f t
  let K := fun t => (c t:ℂ)*g.g t
  have hd (t : ℝ) : HasDerivAt K (f t+d t) t := by
    have ha := ((x.dconvolution j t).const_mul p).fun_sub ((x.dconvolution l t).const_mul q)
    convert ha.ofReal_comp.fun_mul (g.dg t) using 1
    unfold f d c
    push_cast
    ring
  have hif : Integrable f := by
    have he : f = (fun t => (p:ℂ)*((x.weight j t:ℂ)*g.g t)) -
        (fun t => (q:ℂ)*((x.weight l t:ℂ)*g.g t)) := by
      funext t
      rw [Pi.sub_apply]
      unfold f
      push_cast
      ring
    rw [he]
    exact ((g.charge_int j).const_mul _).sub ((g.charge_int l).const_mul _)
  have hi := u.mean_integrable x.mass.dynamics x.mass.ends hr
  have hb (t : ℝ) : ‖d t‖ ≤ u.meanDensity t := by
    unfold d Levels.meanDensity
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul (x.convolution_mix j l hp hp' hq hq' t) (g.bound t) (norm_nonneg _)
      ((abs_nonneg _).trans (x.convolution_mix j l hp hp' hq hq' t))
  have hid : Integrable d := by
    refine hi.mono' ?_ (ae_of_all _ hb)
    have he : d = deriv K - f := by funext t; rw [Pi.sub_apply,(hd t).deriv,add_sub_cancel_left]
    rw [he]
    exact (measurable_deriv K).aestronglyMeasurable.sub hif.aestronglyMeasurable
  have h0 : Tendsto K atBot (𝓝 0) := by
    simpa [K,c] using (((x.convolution_bot j).const_mul p).sub
      ((x.convolution_bot l).const_mul q)).ofReal.mul g.bot
  have h1 : Tendsto K atTop (𝓝 0) := by
    simpa [K,c] using (((x.convolution_top j).const_mul p).sub
      ((x.convolution_top l).const_mul q)).ofReal.mul g.top
  have he := integral_of_hasDerivAt_of_tendsto hd (hif.add hid) h0 h1
  rw [integral_add hif hid,sub_zero] at he
  rw [eq_neg_of_add_eq_zero_left he,norm_neg]
  exact norm_integral_le_of_norm_le hi (ae_of_all _ hb)

end
end HeunSpectralTrees.Finite.High
