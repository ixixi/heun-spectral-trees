module

public import HeunSpectralTrees.Main.Admissible
public import HeunSpectralTrees.Main.Recovery

/-! # Moments of weak spectral limits -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Polynomial MeasureTheory Metric Filter Topology BoundedContinuousFunction

variable {k : ℕ} {A : ℕ → Operator k} {B : Operator k} {N : ℕ → ℕ}
  {μ : ProbabilityMeasure ℂ}

theorem bounded_power_extension {R : ℝ} (hR : 0 < R) (m : ℕ) :
    ∃ f : ℂ →ᵇ ℂ, ∀ x ∈ closedBall (0 : ℂ) R, f x = x^m := by
  let p (x : ℂ) := ((R / max R ‖x‖ : ℝ) : ℂ) * x
  have hp : Continuous p := by
    exact (Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_const.max continuous_norm)
        (fun _ => (hR.trans_le (le_max_left _ _)).ne'))).mul continuous_id
  have hb (x : ℂ) : ‖p x‖ ≤ R := by
    have hmax : 0 < max R ‖x‖ := hR.trans_le (le_max_left _ _)
    rw [show p x = ((R / max R ‖x‖ : ℝ) : ℂ) * x from rfl, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR.le hmax.le)]
    exact (mul_le_mul_of_nonneg_left (le_max_right R ‖x‖) (div_nonneg hR.le hmax.le)).trans_eq
      (div_mul_cancel₀ _ hmax.ne')
  have hbp (x : ℂ) : ‖p x ^ m‖ ≤ R^m := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb x) _
  let f : C(ℂ, ℂ) := ⟨fun x => p x ^ m, hp.pow _⟩
  have hd (x y : ℂ) : dist (f x) (f y) ≤ R^m + R^m := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hbp x) (hbp y))
  refine ⟨mkOfBound f _ hd, fun x hx => ?_⟩
  rw [mem_closedBall, dist_zero_right] at hx
  change p x ^ m = _
  simp [p, max_eq_left hx, hR.ne']

theorem weak_moment {R : ℝ} (hR : 0 < R) {μs : ℕ → ProbabilityMeasure ℂ}
    (h : ∀ᶠ i in atTop, (μs i : Measure ℂ) (closedBall 0 R)ᶜ = 0)
    (hw : Tendsto μs atTop (𝓝 μ)) (m : ℕ) :
    Tendsto (fun i => ∫ z, z^m ∂(μs i : Measure ℂ)) atTop
      (𝓝 (∫ z, z^m ∂(μ : Measure ℂ))) := by
  obtain ⟨f,hf⟩ := bounded_power_extension hR m
  have hident (ν : ProbabilityMeasure ℂ) (hv : (ν : Measure ℂ) (closedBall 0 R)ᶜ = 0) :
      ∫ z, f z ∂(ν : Measure ℂ) = ∫ z, z^m ∂(ν : Measure ℂ) := by
    have ha : ∀ᵐ z ∂(ν : Measure ℂ), z ∈ closedBall 0 R := hv
    exact integral_congr_ae (ha.mono hf)
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hw f
  rw [hident μ (Selection.concentration_of_convergence hw h)] at ht
  exact ht.congr' (h.mono fun i hi => hident (μs i) hi)

theorem CoefficientsTendsto.limit_moments (hA : CoefficientsTendsto A B)
    (hN : Tendsto N atTop atTop)
    (hw : Tendsto (fun i => (A i).spectralMeasure (N i)) atTop (𝓝 μ)) (m : ℕ) :
    (∫ z, z^m ∂(μ : Measure ℂ)) = B.moment m := by
  obtain ⟨_,hR,h⟩ := hA.spectral_concentration hN
  exact tendsto_nhds_unique (weak_moment hR h hw m) (CoefficientsTendsto.moments B hA hN m)

theorem limit_recovery {C D : Operator k} {ν : ProbabilityMeasure ℂ}
    (hC : Tendsto C.spectralMeasure atTop (𝓝 μ)) (hD : Tendsto D.spectralMeasure atTop (𝓝 ν))
    (h : ∀ m, 1 ≤ m → m ≤ k+1 →
      (∫ z, z^m ∂(μ : Measure ℂ)) = ∫ z, z^m ∂(ν : Measure ℂ)) :
    C.Q k = D.Q k := by
  have hc : CoefficientsTendsto (fun _ => C) C := fun _ _ _ _ => tendsto_const_nhds
  have hd : CoefficientsTendsto (fun _ => D) D := fun _ _ _ _ => tendsto_const_nhds
  exact C.recovery D fun m hm hl =>
    (hc.limit_moments tendsto_id hC m).symm.trans ((h m hm hl).trans
      (hd.limit_moments tendsto_id hD m))

end HeunSpectralTrees.Operator
