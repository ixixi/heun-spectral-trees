module

public import HeunSpectralTrees.Finite.PhysicalIntegral

@[expose] public section

/-! # Convergence along a complete seam -/

namespace HeunSpectralTrees.Finite.OpenHalf

open High.Strip Set Filter Topology MeasureTheory Real

noncomputable section

variable {k : ℕ} {T : ℂ} {A : ℂ → ℂ} {V Ω : Set ℂ}

theorem ray (hk : 0 < k) (h : OpenHalf k T V A Ω) (ha : A 0 = 0)
    (hm : ∀ t : ℝ, 0 ≤ t → (t:ℂ) ∈ closure V) :
    IntegrableOn (fun t : ℝ => 1/A t) (Ioi 0) := by
  obtain ⟨M,_,hM⟩ := h.ends.far_bound
  obtain ⟨a,hh⟩ := eventually_atTop.mp (along_iff.mp hM)
  let b := max a 1
  have hb : 0 < b := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hc : ContinuousOn (fun t : ℝ => 1/A t) (Ioi b) := by
    refine continuousOn_const.div (h.closed.comp Complex.continuous_ofReal.continuousOn
      (fun t ht => hm t (hb.trans ht).le)) ?_
    intro t ht e
    have h₀ : (0:ℂ) ∈ closure V := by simpa using hm 0 le_rfl
    exact Complex.ofReal_ne_zero.mpr (hb.trans ht).ne'
      (h.inj (hm t (hb.trans ht).le) h₀ (e.trans ha.symm))
  have hf : IntegrableOn (fun t : ℝ => 1/A t) (Ioi b) := by
    refine ((integrableOn_exp_neg_Ioi b).const_mul M).mono'
      (hc.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp := hb.trans ht
    exact hh t ((le_max_left a 1).trans ht.le) _ rfl
      ⟨hm t hp.le,Complex.ofReal_ne_zero.mpr hp.ne'⟩
  have hi : IntegrableOn (fun t : ℝ => 1/A t) (Ioc 0 b) := by
    simpa only [mul_one] using! h.segment hk ha hb one_ne_zero
      (fun t ht => by simpa using hm t ht.1)
  exact (hi.union hf).mono_set fun t ht => (le_or_gt t b).imp (fun e => ⟨ht,e⟩) id

end
end HeunSpectralTrees.Finite.OpenHalf
