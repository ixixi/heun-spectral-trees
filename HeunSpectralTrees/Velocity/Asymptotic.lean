module

public import HeunSpectralTrees.Velocity.Winding

@[expose] public section

/-! # Real part of the logarithm and its angular derivative at the ends -/

namespace HeunSpectralTrees.Velocity
open Complex Real Set Filter Topology Finite.High MeasureTheory
noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l}
variable {u : Transported v} (a : Branch u)
variable {L : Filter ℝ} {c : ℂ}

theorem disp_limit (h : u.End L c) (hc : c ≠ 0) :
    TendstoUniformlyOn (fun t w => (disp a t (2*π*w)).re)
      (fun _ => -Real.log ‖c‖) L (Icc 0 1) := by
  have hn := norm_pos_iff.mpr hc
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp
    (Real.continuousAt_log hn.ne').neg ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.G δ hδ] with t ht w hw
  have hb := (dist_norm_norm_le _ _).trans_lt (show ‖c*phaseFactor (-1) (2*π*w)-u.G t (2*π*w)‖ < δ by rw [← dist_eq_norm]; exact ht w hw)
  rw [norm_mul,phaseFactor_norm,mul_one,dist_comm] at hb
  have he := hδ' hb
  simp only [disp_norm a,Pi.neg_apply,Real.log_exp,neg_neg] at he
  rw [dist_comm]
  exact he

theorem angular_decay {G d z : ℂ} {ε : ℝ} (hε : 0 < ε) (hz : 0 < ‖z‖)
    (hG : ‖G-z‖ < ‖z‖/2) (h₁ : ‖G-z‖ < ε*‖z‖/4)
    (h₂ : ‖d - -I*z‖ < ε*‖z‖/4) : ‖-(d/G)-I‖ < ε := by
  have he : ‖z‖/2 ≤ ‖G‖ := by
    rw [norm_sub_rev] at hG
    linarith only [hG,norm_le_norm_sub_add z G]
  have hh : 0 < ‖G‖ := (half_pos hz).trans_le he
  have h : -(d/G)-I = -((d - -I*z)+I*(G-z))/G := by
    field_simp [norm_pos_iff.mp hh]
    ring
  rw [h,norm_div,norm_neg,div_lt_iff₀ hh]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_mul,norm_I,one_mul]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left he hε.le]

theorem rate_limit (h : u.End L c) (hc : c ≠ 0) :
    TendstoUniformlyOn (fun t w => (angleRate u t (2*π*w)).re) 0 L (Icc 0 1) := by
  have hn := norm_pos_iff.mpr hc
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.G (‖c‖/2) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp h.G (ε*‖c‖/4) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp h.d (ε*‖c‖/4) (by positivity)] with t h₀ h₁ h₂ w hw
  simp only [Pi.zero_apply,Real.dist_eq,zero_sub,abs_neg]
  apply lt_of_le_of_lt (abs_re_le_norm _)
  have he : ‖c*phaseFactor (-1) (2*π*w)‖ = ‖c‖ := by rw [norm_mul,phaseFactor_norm,mul_one]
  unfold angleRate
  refine angular_decay (z := c*phaseFactor (-1) (2*π*w)) hε (he.symm ▸ hn) ?_ ?_ ?_
  · rw [← dist_eq_norm,dist_comm,he]; exact h₀ w hw
  · rw [← dist_eq_norm,dist_comm,he]; exact h₁ w hw
  · rw [← dist_eq_norm,dist_comm,he]; exact h₂ w hw

end
end HeunSpectralTrees.Velocity
