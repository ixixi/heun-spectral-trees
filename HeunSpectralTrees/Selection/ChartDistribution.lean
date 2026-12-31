module

public import HeunSpectralTrees.Selection.ChartRadial
public import HeunSpectralTrees.Selection.ChartPositive

/-!
# Cauchy transform in the sense of distributions
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Real Set

namespace HeunSpectralTrees.Selection

variable {p : ℂ → ℝ}

theorem poleApprox_tendsto (hc : HasCompactSupport p) (hp : Continuous p) (x : ℂ) :
    Tendsto (fun n ↦ ∫ z, (2*slopeEps n / (regSquare (slopeEps n) (z-x))^2) * p z)
      atTop (𝓝 (2*π*p x)) := by
  obtain ⟨C,hC⟩ := hc.isCompact.exists_bound_of_continuousOn hp.continuousOn
  have hb (z : ℂ) : ‖p z‖ ≤ max C 0 := by
    by_cases h : p z = 0
    · simp [h]
    exact (hC z (subset_tsupport p h)).trans (le_max_left _ _)
  have hr : Tendsto (fun n ↦ √(slopeEps n)) atTop (𝓝 0) := by
    simpa using tendsto_slopeEps.sqrt
  have h := tendsto_integral_of_dominated_convergence
    (F := fun n u ↦ poleApprox u * p (x + √(slopeEps n) • u))
    (f := fun u ↦ poleApprox u * p x) (fun u ↦ ‖poleApprox u‖ * max C 0)
    (fun n ↦ by unfold poleApprox; apply Measurable.aestronglyMeasurable; fun_prop)
    (poleApprox_mass.1.norm.mul_const _)
    (fun n ↦ .of_forall fun u ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
    (.of_forall fun u ↦ by
      have hu : Tendsto (fun n ↦ x + √(slopeEps n) • u) atTop (𝓝 x) := by
        simpa using (hr.smul_const u).const_add x
      exact ((hp.tendsto x).comp hu).const_mul _)
  rw [integral_mul_const,poleApprox_mass.2] at h
  exact h.congr fun n ↦ (poleApprox_scale x p (slopeEps_pos n)).symm

theorem pole_barTest (hc : HasCompactSupport p) (hp : ContDiff ℝ 1 p) (x : ℂ) :
    (∫ z, 1/(z-x) * barTest p z) = -((2*π*p x : ℝ) : ℂ) := by
  let w := fun z : ℂ ↦ z-x
  have hd (z : ℂ) : deriv w z = 1 := ((hasDerivAt_id' z).sub_const x).deriv
  have hw : ∀ z ∈ tsupport p, AnalyticAt ℂ w z := fun _ _ ↦ analyticAt_id.sub analyticAt_const
  have h := chartField_limit hc.isCompact hw (fun _ _ _ _ h ↦ sub_left_inj.mp h)
    (fun z _ ↦ by rw [hd]; exact one_ne_zero)
    (barTest_continuous hp) (barTest_support _) (ContinuousLinearMap.id ℝ ℂ)
  have h' : Tendsto (fun n ↦ ∫ z, chartField (slopeEps n) w z * barTest p z)
      atTop (𝓝 (-((2*π*p x : ℝ) : ℂ))) := by
    apply ((Complex.continuous_ofReal.tendsto _).comp (poleApprox_tendsto hc hp.continuous x)).neg.congr
    intro n
    rw [chartField_test (slopeEps_pos n) hc hp hw]
    simp only [hd,map_one,one_mul]
    rfl
  simp only [ContinuousLinearMap.id_apply,hd,one_mul] at h
  exact tendsto_nhds_unique h h'

/-- Here barTest p is twice ∂̄p. The identity is ∂̄Cμ = πμ for real tests. -/
theorem cauchy_barTest {μ : ProbabilityMeasure ℂ}
    (hs : IsCompact (μ : Measure ℂ).support)
    (hc : HasCompactSupport p) (hp : ContDiff ℝ 1 p) :
    Integrable (fun z ↦ cauchy μ z * barTest p z) volume ∧
    (∫ z, cauchy μ z * barTest p z) =
      -((2*π*(∫ x, p x ∂(μ : Measure ℂ)) : ℝ) : ℂ) := by
  obtain ⟨hi,_,h⟩ := pulledField_fubini (w := id) measurable_id hc.isCompact
    (fun _ _ ↦ analyticAt_id) (Set.injOn_id _) (fun z _ ↦ by simp) hs
    (barTest_continuous hp) (barTest_support p)
  simp only [pulledField,pulledPole,deriv_id,one_mul,id_eq,pole_barTest hc hp] at hi h
  exact ⟨hi,h.trans (by rw [integral_neg,integral_complex_ofReal,integral_const_mul])⟩

end HeunSpectralTrees.Selection
