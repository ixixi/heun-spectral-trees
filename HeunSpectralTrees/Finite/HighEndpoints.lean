module

public import HeunSpectralTrees.Finite.HighDifferentiate
public import HeunSpectralTrees.Finite.HighDissipation

@[expose] public section

/-! # End estimates for the normalized angular field -/

namespace HeunSpectralTrees.Finite.High.Transported

open Real Set MeasureTheory Filter Topology
open scoped ComplexConjugate

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l}

structure End (u : Transported v) (L : Filter ℝ) (c : ℂ) : Prop where
  G : TendstoUniformlyOn (fun t w => u.G t (2*π*w)) (fun w => c*phaseFactor (-1) (2*π*w))
    L (Icc (0:ℝ) 1)
  d : TendstoUniformlyOn (fun t w => u.d t (2*π*w))
    (fun w => -Complex.I*(c*phaseFactor (-1) (2*π*w))) L (Icc (0:ℝ) 1)

namespace End

variable {u : Transported v} {L : Filter ℝ} {c : ℂ} (h : u.End L c)

include h
theorem seam : Tendsto (fun t => u.G t 0) L (𝓝 c) := by
  simpa [phaseFactor] using h.G.tendsto_at (left_mem_Icc.mpr zero_le_one)

theorem d_bounded : ∀ᶠ t in L, ∀ w ∈ Icc (0:ℝ) 1, ‖u.d t (2*π*w)‖ ≤ ‖c‖+1 := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.d 1 one_pos] with t ht w hw
  have e := ht w hw
  have h₁ := norm_sub_norm_le (u.d t (2*π*w)) (-Complex.I*(c*phaseFactor (-1) (2*π*w)))
  rw [dist_comm, dist_eq_norm] at e
  have h₂ := h₁.trans e.le
  simp [phaseFactor_norm] at h₂
  linarith

variable [L.IsCountablyGenerated]

theorem signed_limit : Tendsto u.A L (𝓝 (‖c‖^2)) := by
  let F := fun t w => conj (u.d t (2*π*w))*u.G t (2*π*w)
  have hl : ∀ᵐ w ∂Velocity.turn, Tendsto (fun t => F t w) L (𝓝 (Complex.I*(‖c‖^2:ℝ))) := by
    filter_upwards [Velocity.mem_turn] with w hw
    have h' := Ioc_subset_Icc_self hw
    have he := (h.d.tendsto_at h').star.mul (h.G.tendsto_at h')
    have hc : conj (-Complex.I*(c*phaseFactor (-1) (2*π*w)))*
        (c*phaseFactor (-1) (2*π*w)) = Complex.I*(‖c‖^2:ℝ) := by
      rw [map_mul,map_neg,Complex.conj_I,neg_neg,mul_assoc,Complex.conj_mul',
        ← Complex.ofReal_pow,norm_mul,phaseFactor_norm,mul_one]
    rw [← hc]
    exact he
  have ht : Tendsto (fun t => ∫ w, F t w ∂Velocity.turn) L
      (𝓝 (∫ _ : ℝ, Complex.I*(‖c‖^2:ℝ) ∂Velocity.turn)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (‖c‖+1)*u.M)
      (Eventually.of_forall fun t => (turn_iff.mp (u.area_int t)).aestronglyMeasurable)
      ?_ (integrable_const _) hl
    filter_upwards [h.d_bounded] with t ht
    filter_upwards [Velocity.mem_turn] with w hw
    unfold F
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_mul (ht w (Ioc_subset_Icc_self hw)) (u.bounded t _) (norm_nonneg _) (by positivity)
  have he : (∫ _ : ℝ, Complex.I*(‖c‖^2:ℝ) ∂Velocity.turn) = Complex.I*(‖c‖^2:ℝ) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simp
  rw [he] at ht
  unfold A
  simpa only [A,Slice.signed,intervalIntegral.integral_of_le zero_le_one,F,
    Function.comp_def,Complex.I_mul_im,Complex.ofReal_re] using!
      (Complex.continuous_im.continuousAt.tendsto.comp ht)

end End
end
end HeunSpectralTrees.Finite.High.Transported
