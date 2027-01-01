module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! # A positive profile with opposite logarithmic slopes at its two ends -/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory Set Filter Topology

noncomputable section

theorem decay_right {f w : ℝ → ℝ} {c : ℝ} (hc : c < 0)
    (hw : Tendsto w atTop (𝓝 c)) (hf : ∀ t, 0 < f t)
    (hd : ∀ t, HasDerivAt f (w t*f t) t) :
    Tendsto f atTop (𝓝 0) ∧ IntegrableOn f (Ioi 0) := by
  let m := c/2
  have hm : m < 0 := by unfold m; linarith
  have he := hw.eventually (gt_mem_nhds (show c < m by unfold m; linarith))
  obtain ⟨a,ha⟩ := eventually_atTop.1 he
  let g := fun t : ℝ => f t*Real.exp (-(m*t))
  have hg : ∀ t, HasDerivAt g ((w t-m)*g t) t := by
    intro t
    have h1 := (hd t).fun_mul (((hasDerivAt_id' t).const_mul m).neg.exp)
    convert h1 using 1
    simp only [g,Pi.neg_apply]
    ring
  have hg' : AntitoneOn g (Ici a) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).hasDerivWithinAt) ?_
    intro t ht
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha t (interior_subset ht)).le)
      (mul_pos (hf t) (Real.exp_pos _)).le
  have hle : ∀ t, a ≤ t → f t ≤ g a*Real.exp (m*t) := by
    intro t h
    have h1 := hg' self_mem_Ici (mem_Ici.mpr h) h
    change f t * Real.exp (-(m*t)) ≤ g a at h1
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at h1
    exact h1
  have ht : Tendsto (fun t => g a * Real.exp (m*t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ => m*t) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg hm).mpr tendsto_id
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp hmul).const_mul (g a)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun t => (hf t).le) ((eventually_ge_atTop a).mono hle)
  · have hi : IntegrableOn f (Ioi a) := by
      refine ((integrableOn_exp_mul_Ioi hm a).const_mul (g a)).mono'
        hfc.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (hf t).le]
      exact hle t (mem_Ioi.mp ht).le
    refine ((hfc.integrableOn_Icc (a := 0) (b := a)).union hi).mono_set ?_
    intro t ht
    rcases le_or_gt t a with h|h
    · exact Or.inl ⟨(mem_Ioi.mp ht).le,h⟩
    · exact Or.inr h

theorem decay_both {f w : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : b < 0)
    (h₁ : Tendsto w atBot (𝓝 a)) (h₂ : Tendsto w atTop (𝓝 b))
    (hf : ∀ t, 0 < f t) (hd : ∀ t, HasDerivAt f (w t*f t) t) :
    Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 0) ∧ Integrable f := by
  have hh : ∀ t, HasDerivAt (fun x => f (-x)) (-w (-t)*f (-t)) t := by
    intro t
    convert (hd (-t)).comp t (hasDerivAt_id' t).neg using 1
    · rfl
    · ring
  have hleft : Tendsto (fun t : ℝ => -w (-t)) atTop (𝓝 (-a)) :=
    (h₁.comp tendsto_neg_atTop_atBot).neg
  obtain ⟨hl,hli⟩ := decay_right (neg_neg_of_pos ha) hleft (fun t => hf (-t)) hh
  obtain ⟨hr,hri⟩ := decay_right hb h₂ hf hd
  have ht : Tendsto f atBot (𝓝 0) := by
    simpa [Function.comp_def] using hl.comp tendsto_neg_atBot_atTop
  have hle : IntegrableOn f (Iic 0) := by
    refine Iff.mpr integrableOn_Iic_iff_integrableOn_Iio ?_
    have hli' : IntegrableOn (fun t : ℝ => f (-t)) (Ioi (-(0:ℝ))) := by simpa using hli
    simpa [Function.comp_def] using hli'.comp_neg_Iio (c := (0:ℝ))
  exact ⟨ht,hr,integrableOn_univ.mp ((Iic_union_Ioi (a := (0:ℝ))) ▸ hle.union hri)⟩

end
end HeunSpectralTrees.Finite.High
