module

public import HeunSpectralTrees.Finite.LowTrace
public import HeunSpectralTrees.Finite.LowAxisIntegrable
public import HeunSpectralTrees.Finite.LowUpper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! # Rotating the two-ray contour by way of horizontal lines -/

namespace HeunSpectralTrees.Finite.Low

open HeunSpectralTrees.LowRadial Filter Set MeasureTheory Topology Complex

noncomputable section

variable {k : ℕ}

theorem axis_rotation (hk : 1 < k) (X : Fin (k+1) → ℝ)
    (hn : ∀ j, X j ≠ 0) (hd : Integrable (axisDensity X)) : AxisIdentity X := by
  let F (A t : ℝ) := upperForm X (t+A*I)
  have hc {A : ℝ} (ha : 0 < A) : Continuous (F A) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (upper_differentiable X hn ((t:ℂ)+A*I) (by simpa using ha)).continuousAt.comp
      (f := fun t : ℝ => (t:ℂ)+A*I) (by fun_prop)
  have hl {s : Set ℝ} {g : ℝ → ℂ} (hs : MeasurableSet s)
      (h : ∀ t ∈ s, t ≠ 0 → (∀ j, t ≠ X j) → Tendsto (fun A => F A t) (𝓝[>] 0) (𝓝 (g t))) :
      Tendsto (fun A => ∫ t in s, F A t) (𝓝[>] 0) (𝓝 (∫ t in s, g t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (axisDensity X) ?_
      (Eventually.of_forall fun A => ae_restrict_of_ae (upper_majorant hk X hn A))
      hd.integrableOn ?_
    · filter_upwards [eventually_mem_nhdsWithin] with A hA
      exact (hc (mem_Ioi.mp hA)).aestronglyMeasurable
    filter_upwards [ae_restrict_of_ae (axis_regular X),ae_restrict_mem hs] with t ht ht'
    exact h t ht' ht.1 ht.2
  have hp := hl (g := fun t => phase k (positiveCount X t)*axisDensity X t)
    measurableSet_Ioi (fun t ht _ => positive_trace X hn (mem_Ioi.mp ht))
  let g (t : ℝ) := -(phase k (1-(negativeCount X (-t):ℤ))*axisDensity X t)
  have hm := hl (g := g) (measurableSet_Iic (a := (0:ℝ)))
    (fun t ht hnz => negative_trace X hn (lt_of_le_of_ne (mem_Iic.mp ht) hnz))
  have hz : ∀ᶠ A in 𝓝[>] (0:ℝ), (∫ t in Iic (0:ℝ), F A t) + (∫ t in Ioi (0:ℝ), F A t) = 0 := by
    filter_upwards [eventually_mem_nhdsWithin] with A hA
    have hi : Integrable (F A) :=
      hd.mono' (hc (mem_Ioi.mp hA)).aestronglyMeasurable (upper_majorant hk X hn A)
    rw [intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn]
    exact upper_line_zero hk X hn hd (mem_Ioi.mp hA)
  have hh := tendsto_nhds_unique (hm.add hp) ((tendsto_const_nhds (x := (0:ℂ))).congr' (hz.mono fun _ h => h.symm))
  have hr : (∫ t in Iic (0:ℝ), g t) = -(∫ t in Ioi (0:ℝ),
      phase k (1-(negativeCount X t:ℤ))*axisDensity X (-t)) := by
    have hr' := integral_comp_neg_Ioi 0 g
    rw [neg_zero] at hr'
    rw [← hr']
    simp only [g,neg_neg,integral_neg]
  rw [hr,neg_add_eq_sub,sub_eq_zero] at hh
  exact hh

theorem axis_identity (hk : 1 < k) (X : Fin (k+1) → ℝ)
    (hi : Function.Injective X) (hn : ∀ j, X j ≠ 0) : AxisIdentity X :=
  axis_rotation hk X hn (axis_integrable hk X hi hn)

theorem axis_data (hk : 1 < k) (X : Fin (k+1) → ℝ)
    (hi : Function.Injective X) (hn : ∀ j, X j ≠ 0) : AxisData X := by
  have hd := axis_integrable hk X hi hn
  exact ⟨hd,axis_rotation hk X hn hd⟩

end
end HeunSpectralTrees.Finite.Low
