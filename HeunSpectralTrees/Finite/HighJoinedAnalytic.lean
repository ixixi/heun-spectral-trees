module

public import HeunSpectralTrees.Finite.HighJoined

@[expose] public section

/-! # Analytic continuation at the two real seams -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

variable {k : ℕ} {r : ℝ} {A B : ℂ → ℂ} {z : ℂ}

theorem extended_seam (k : ℕ) (r : ℝ) (h : z.im = 0) :
    extended k r z = arclength k r z.re := by
  rw [extended_eq k r h.ge,U_line_real k r h]

theorem mirror_seam (hz : z.im = 2*π/k) : mirror k z = z.re := by
  apply Complex.ext
  · simp [mirror,tipPoint,two_mul]
  rw [mirror_im,hz,sub_self,ofReal_im]

theorem reflected_seam (hz : z.im = 2*π/k) : reflected k r z = arclength k r z.re := by
  rw [reflected,mirror_seam hz,extended_seam k r (ofReal_im _),ofReal_re,conj_ofReal]

theorem joined_zero (k : ℕ) (r : ℝ) (A B : ℂ → ℂ) (x : ℝ) :
    joined k r A B x = A (arclength k r x) := by
  have hz : (x:ℂ) ∈ enclosed k := by simpa [enclosed] using (show (0:ℝ) ≤ π/k by positivity)
  rw [joined_left hz,U_real]

theorem joined_end (hk : 0 < k) (hz : z.im = 2*π/k) :
    joined k r A B z = B (arclength k r z.re) := by
  have h : π/k < z.im := by
    rw [hz]
    exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) (by positivity)
  rw [joined,splice,ite_eq_right h.not_ge,Function.comp_apply,reflected_seam hz]

theorem analytic_mirror (h : AnalyticAt ℂ (extended k r) (mirror k z)) :
    AnalyticAt ℂ (reflected k r) z := by
  refine analyticAt_iff_eventually_differentiableAt.mpr ?_
  filter_upwards [(mirror_cont k).continuousAt.eventually h.eventually_analyticAt] with w hw
  exact mirror_analytic hw.differentiableAt

theorem Pair.analytic (hk : 2 < k) (hr : 0 < r) (h : Pair k r A B)
    (hz : z ∈ full k) : AnalyticAt ℂ (joined k r A B) z := by
  have h₀ : 0 < k := by omega
  have h₁ : 1 < k := by omega
  have hp : 0 < π/k := by positivity
  have he {w : ℂ} (hw : w.im = 0) : AnalyticAt ℂ (extended k r) w :=
    extended_analytic h₁ hr w ⟨by linarith,by linarith⟩
  rcases hz.1.eq_or_lt with ha | ha
  · have hx : AnalyticAt ℂ A (extended k r z) := by
      rw [extended_seam k r ha.symm]
      exact h.left_seam _ (arclength_pos h₀ hr _)
    refine (hx.comp (he ha.symm)).congr ?_
    filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds (ha.symm.trans_lt hp))]
      with w hw
    exact (splice_lower hw.le).symm
  rcases hz.2.eq_or_lt with hb | hb
  · have hx : AnalyticAt ℂ B (reflected k r z) := by
      rw [reflected_seam hb]
      exact h.right_seam _ (arclength_pos h₀ hr _)
    have hm := he (w := mirror k z) (by rw [mirror_im,hb,sub_self])
    refine (hx.comp (analytic_mirror hm)).congr ?_
    have hy : π/k < z.im := by
      rw [hb]
      exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) (by positivity)
    filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds hy)] with w hw
    exact (ite_eq_right hw.not_ge).symm
  exact h.analytic_inside hk hr z ⟨ha,hb⟩

end
end HeunSpectralTrees.Finite.High.Strip
