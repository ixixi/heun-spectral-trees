module
public import HeunSpectralTrees.Velocity.Difference

/-! The time derivative of the angular area pairing, without mixed second derivatives. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Velocity
open MeasureTheory Filter Set Real Topology

variable {f fθ ft g gθ gt : ℝ → ℝ → ℝ}

theorem diff_bound (hf : Regular f fθ ft) (hg : Regular g gθ gt) (t : ℝ) :
    ∃ L, ∀ᶠ s in 𝓝[≠] t, ∀ w ∈ Ioc (0:ℝ) 1, |diff f fθ g gθ t s w| ≤ L := by
  obtain ⟨B,hB,hf'⟩ := hf.loc t
  obtain ⟨C,_,hg'⟩ := hg.loc t
  refine ⟨B*C+B*C,?_⟩
  filter_upwards [hf'.filter_mono nhdsWithin_le_nhds,hg'.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hs hs' hst w hw
  have h₁ : |quotient f t s w| ≤ B := qbound hst (hs w hw).2
  have h₂ : |quotient g t s w| ≤ C := qbound hst (hs' w hw).2
  unfold diff
  apply (abs_sub _ _).trans
  simp only [abs_mul]
  exact add_le_add (mul_le_mul (hs w hw).1 h₂ (abs_nonneg _) hB)
    (mul_le_mul h₁ (hg'.self_of_nhds w hw).1 (abs_nonneg _) hB)

theorem jacobianInt (hf : Regular f fθ ft) (hg : Regular g gθ gt) (t : ℝ) :
    IntervalIntegrable (fun w => fθ t (2*π*w)*gt t (2*π*w) - ft t (2*π*w)*gθ t (2*π*w))
      volume 0 1 := by
  obtain ⟨_,hb⟩ := diff_bound hf hg t
  exact int_angle.mpr (limit_mean (diffInt hf hg t) hb (diff_limit hf hg t)).1

theorem jacobian (hf : Regular f fθ ft) (hg : Regular g gθ gt) (t : ℝ) :
    HasDerivAt (fun u => ∫ w in (0:ℝ)..1, fθ u (2*π*w)*g u (2*π*w))
      (∫ w in (0:ℝ)..1, fθ t (2*π*w)*gt t (2*π*w) - ft t (2*π*w)*gθ t (2*π*w)) t := by
  obtain ⟨_,hb⟩ := diff_bound hf hg t
  simp_rw [mean_turn]
  rw [hasDerivAt_iff_tendsto_slope]
  exact (limit_mean (diffInt hf hg t) hb (diff_limit hf hg t)).2.congr'
    (Eventually.of_forall (slope_parts hf hg t))

end HeunSpectralTrees.Velocity
