module

public import HeunSpectralTrees.Finite.LowDecay
public import HeunSpectralTrees.Finite.LowSingular

@[expose] public section

/-! # Integrability of the boundary density on the entire line -/

namespace HeunSpectralTrees.Finite.Low

open HeunSpectralTrees.LowRadial Filter Set MeasureTheory Topology

noncomputable section

variable {k : ℕ}

theorem axis_integrable (hk : 1 < k) (X : Fin (k+1) → ℝ)
    (hi : Function.Injective X) (hn : ∀ j, X j ≠ 0) : Integrable (axisDensity X) := by
  have ha : 0 < (k:ℝ)⁻¹ := by positivity
  have ha' : (k:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hk)
  have hloc : LocallyIntegrable (axisDensity X) volume :=
    singular_product (by linarith) (by linarith) hi hn
  refine integrable_iff_integrableAtFilter_atBot_atTop.mpr ⟨?_,hloc⟩
  obtain ⟨R,hR⟩ := eventually_atTop.1 (upper_tail hk X hn)
  let B := max R 1
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hh {t : ℝ} (ht : B < |t|) :
      ‖axisDensity X t‖ ≤ outerFactor X * |t| ^ (-2:ℝ) := by
    rw [← axis_norm,Real.norm_eq_abs,abs_norm,Real.rpow_neg (abs_nonneg _),
      Real.rpow_two,← div_eq_mul_inv]
    exact hR |t| ((le_max_left _ _).trans ht.le) (t:ℂ) (by simp)
  have hp := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hb).const_mul
      (outerFactor X)
  have hm : IntegrableOn (fun t : ℝ => outerFactor X * (-t) ^ (-2:ℝ)) (Iio (-B)) := by
    exact IntegrableOn.comp_neg_Iio (c := -B) (by simpa only [neg_neg, IntegrableOn] using hp)
  constructor
  · refine ⟨Iio (-B),Iio_mem_atBot _,hm.mono'
      hloc.aestronglyMeasurable.restrict ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    rw [mem_Iio] at ht
    have ht' : |t| = -t := abs_of_neg (by linarith)
    rw [← ht']
    exact hh (by linarith)
  · refine ⟨Ioi B,Ioi_mem_atTop _,hp.mono'
      hloc.aestronglyMeasurable.restrict ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mem_Ioi] at ht
    have ht' := abs_of_pos (hb.trans ht)
    simpa only [ht'] using hh (t := t) (by rwa [ht'])

end
end HeunSpectralTrees.Finite.Low
