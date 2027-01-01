module

public import HeunSpectralTrees.Finite.HighEndpoints
public import HeunSpectralTrees.Finite.HighFirstDeriv

@[expose] public section

/-! # Limits of the projected modes at both ends -/

namespace HeunSpectralTrees.Finite.High.Transported.End

open Real Set MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l}
variable {u : Transported v} {L : Filter ℝ} [L.IsCountablyGenerated] {c : ℂ}

theorem projection (h : u.End L c) (n : ℤ) :
    Tendsto (u.mode n) L (𝓝 (∫ w in (0:ℝ)..1, c*phaseFactor (-1) (2*π*w)*
      phaseFactor n (2*π*w))) := by
  let F := fun t w => u.G t (2*π*w)*phaseFactor n (2*π*w)
  have hc : Continuous (fun w : ℝ => 2*π*w) := by fun_prop
  have hm (t : ℝ) : Continuous (F t) :=
    ((u.cont t).comp hc).mul ((phaseFactor_cont n).comp hc)
  unfold mode Spatial.Circle.coeff
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => u.M)
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_) (integrable_const _) ?_
  · filter_upwards with w
    change ‖u.G t (2*π*w)*phaseFactor n (2*π*w)‖ ≤ u.M
    rw [norm_mul,phaseFactor_norm,mul_one]
    exact u.bounded t _
  · filter_upwards [Velocity.mem_turn] with w hw
    exact (h.G.tendsto_at (Ioc_subset_Icc_self hw)).mul_const _

theorem first (h : u.End L c) : Tendsto (u.mode 1) L (𝓝 c) := by
  have he (w : ℝ) : c*phaseFactor (-1) (2*π*w)*phaseFactor 1 (2*π*w) = c := by
    rw [mul_assoc,phaseFactor,phaseFactor,← Complex.exp_add]
    simp
  simpa only [he,intervalIntegral.integral_const,sub_zero,one_smul] using h.projection 1

theorem full_wave : Phase.wave (-(2*π)) = 0 := by
  have he := Phase.wave_mul (-(2*π))
  have hp : Complex.I*↑(-(2*π)) = -(2*(π:ℂ)*Complex.I) := by push_cast; ring
  rw [hp,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one,sub_self] at he
  exact (mul_eq_zero.mp he).resolve_left
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr pi_pos.ne')) Complex.I_ne_zero))

theorem mean (h : u.End L c) : Tendsto (u.mode 0) L (𝓝 0) := by
  have he (w : ℝ) : c*phaseFactor (-1) (2*π*w)*phaseFactor 0 (2*π*w) =
      c*Complex.exp (Complex.I*↑(-(2*π))*(w:ℂ)) := by
    simp only [phaseFactor,Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one]
    congr 2
    push_cast
    ring
  have ht := h.projection 0
  simp_rw [he,intervalIntegral.integral_const_mul] at ht
  change Tendsto _ _ (𝓝 (c*Phase.wave (-(2*π)))) at ht
  rwa [full_wave,mul_zero] at ht

end
end HeunSpectralTrees.Finite.High.Transported.End
