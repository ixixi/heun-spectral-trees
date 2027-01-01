module

public import HeunSpectralTrees.Velocity.BranchEnd

@[expose] public section

/-! # Normalizing the displacement by its inner limit -/

namespace HeunSpectralTrees.Velocity
open Complex Real Set Filter Topology Finite.High MeasureTheory
noncomputable section
variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l}
variable {u : Transported v} (a : Branch u)
variable {L : Filter ℝ} {c : ℂ}

theorem limit_log [L.NeBot] (hL : L = atTop ∨ L = atBot) (h : u.End L c) (hc : c ≠ 0) :
    ∃ K : ℂ, Complex.exp K = c ∧
      TendstoUniformlyOn (fun t w => disp a t (2*π*w)) (fun _ => -K) L (Icc 0 1) := by
  obtain ⟨K,hK⟩ := end_chart a hL h hc
  refine ⟨K,?_,?_⟩
  · obtain ⟨s,hs⟩ := hK.exists
    have hn : unwound u s (2*π*0) ≠ 0 := div_ne_zero (field_ne a _ _) (wind_ne _)
    rw [← (hs 0 (left_mem_Icc.mpr zero_le_one)).1,Complex.exp_sub,disp_exp,
      exp_log (div_ne_zero hn hc),div_div_cancel₀ hn]
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hn := norm_pos_iff.mpr hc
    filter_upwards [hK,end_near h (show 0 < ε*‖c‖/2 by positivity)] with s hs hs' w hw
    obtain ⟨he,hle⟩ := hs w hw
    rw [dist_eq_norm,← he,show -(-disp a s (2*π*w)-Complex.log (unwound u s (2*π*w)/c))-
      disp a s (2*π*w) = Complex.log (unwound u s (2*π*w)/c) by ring]
    apply hle.trans_lt
    rw [div_lt_iff₀ hn]
    linarith only [hs' w hw,mul_pos hε hn]

def shifted (K : ℂ) (hK : Complex.exp K = 1) : Branch u where
  W t y := a.W t y-K
  continuous := a.continuous.sub continuous_const
  eq t y := by rw [Complex.exp_sub,hK,div_one,a.eq]

include a in
theorem normalized_branch (h : u.End atBot 1) :
    ∃ b : Branch u, TendstoUniformlyOn (fun t w => disp b t (2*π*w)) 0 atBot (Icc 0 1) := by
  obtain ⟨K,hK,h₀⟩ := limit_log a (Or.inr rfl) h one_ne_zero
  refine ⟨shifted a K hK,?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at h₀ ⊢
  intro ε hε
  filter_upwards [h₀ ε hε] with t ht w hw
  have he : disp (shifted a K hK) t (2*π*w) = disp a t (2*π*w)+K := by
    unfold disp shifted
    dsimp only
    ring
  rw [he,Pi.zero_apply,dist_eq_norm,show 0-(disp a t (2*π*w)+K) =
      -K-disp a t (2*π*w) by ring,← dist_eq_norm]
  exact ht w hw

end
end HeunSpectralTrees.Velocity
