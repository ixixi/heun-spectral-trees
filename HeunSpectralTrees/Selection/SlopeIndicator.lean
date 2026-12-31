module

public import HeunSpectralTrees.Selection.SlopePass

/-!
# The distributional derivative of a slope indicator
-/

@[expose] public noncomputable section

open MeasureTheory Complex Filter Topology Metric

namespace HeunSpectralTrees.Selection

variable {F φ : ℂ → ℂ} {G : ℕ → ℂ → ℂ} {v a : ℂ} {R : ℝ}

theorem bounded_slopeLog (m : ℕ) (v a : ℂ) (R : ℝ) :
    ∃ b : ℝ, ∀ z : ℂ, ‖z‖ ≤ R → (v*(z-a)).re ≤ 0 → ‖slopeLog m (v*(z-a))‖ ≤ b := by
  let K := closedBall (0:ℂ) R ∩ {z : ℂ | (v*(z-a)).re ≤ 0}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le (by fun_prop) continuous_const)
  have hc : ContinuousOn (fun z : ℂ ↦ slopeLog m (v*(z-a))) K := by
    intro z hz
    exact ((contDiffAt_slopeLog m hz.2).continuousAt.comp
      (f := fun z ↦ v*(z-a)) (by fun_prop)).continuousWithinAt
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn hc
  exact ⟨b,fun z hz hz' ↦ hb _ ⟨by rwa [mem_closedBall,dist_zero_right],hz'⟩⟩

theorem slopeLog_test_limit (m : ℕ)
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ)
    (hp : ∀ z, ∃ b : ℝ, 0 ≤ b ∧ φ z = b)
    (hmeas : ∀ i, Measurable (G i))
    (hd : ∀ i, ∀ z ∈ tsupport φ, ContDiffAt ℝ 1 (G i) z)
    (hcut : ∀ i, ∀ z ∈ tsupport φ, (v*(G i z-a)).re ≤ 0)
    (hbar : ∀ i, ∀ z ∈ tsupport φ, ∃ b : ℝ, 0 ≤ b ∧ barDiff (G i) z 1 = b)
    (hbd : ∀ i, ∀ z ∈ tsupport φ, ‖G i z‖ ≤ R)
    (ht : ∀ᵐ z ∂volume, z ∈ tsupport φ → Tendsto (fun i ↦ G i z) atTop (𝓝 (F z))) :
    (∫ z, slopeLog m (v*(F z-a)) * barDiff φ z v).re ≤ 0 := by
  obtain ⟨b,hb⟩ := bounded_slopeLog m v a R
  refine test_pass (G := fun i z ↦ slopeLog m (v*(G i z-a))) (b := b) hc hφ ?_
    (Eventually.of_forall fun i ↦ ae_of_all _ fun z hz ↦ hb _ (hbd i z hz) (hcut i z hz)) ?_
    (fun i ↦ slopeLog_test m hc hφ hp (hd i) (hcut i) (hbar i))
  · intro i; unfold slopeLog; fun_prop
  filter_upwards [ht] with z hz hz'
  have hl := ((hz hz').sub_const a).const_mul v
  have hlim : (v*(F z-a)).re ≤ 0 := le_of_tendsto
    (Complex.continuous_re.continuousAt.tendsto.comp hl)
    (Eventually.of_forall fun i ↦ hcut i z hz')
  exact (contDiffAt_slopeLog m hlim).continuousAt.tendsto.comp hl

theorem slope_indicator_test {A : Set ℂ} (hA : A.Finite) (hv : v ≠ 0)
    (hcone : ∀ w ∈ A, (v*(w-a)).re ≤ 0)
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ)
    (hF : Measurable F) (hvalues : ∀ᵐ z ∂volume, z ∈ tsupport φ → F z ∈ A)
    (hlog : ∀ m, (∫ z, slopeLog m (v*(F z-a)) * barDiff φ z v).re ≤ 0) :
    (∫ z, (if F z = a then (1:ℂ) else 0) * barDiff φ z v).re ≤ 0 := by
  have hb : ∀ᶠ m in atTop, ∀ w ∈ A, ‖slopeLog m (v*(w-a))‖ ≤ 2 := by
    refine (eventually_all_finite hA).mpr fun w hw ↦ ?_
    have hl := (tendsto_slopeLog (hcone w hw)).norm
    have hlt : ‖if v*(w-a) = 0 then (1:ℂ) else 0‖ < 2 := by split <;> norm_num
    exact (hl.eventually (gt_mem_nhds hlt)).mono fun _ h ↦ h.le
  refine test_pass (G := fun m z ↦ slopeLog m (v*(F z-a))) (b := 2) hc hφ ?_ ?_ ?_ hlog
  · intro m; unfold slopeLog; fun_prop
  · filter_upwards [hb] with m hm
    filter_upwards [hvalues] with z hz hz'
    exact hm _ (hz hz')
  filter_upwards [hvalues] with z hz hz'
  simpa only [mul_eq_zero, hv, false_or, sub_eq_zero] using
    tendsto_slopeLog (hcone _ (hz hz'))

end HeunSpectralTrees.Selection
