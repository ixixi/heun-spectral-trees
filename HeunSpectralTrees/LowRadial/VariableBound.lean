module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! # Dominated convergence with a moving integrable bound -/

namespace HeunSpectralTrees.LowRadial
open MeasureTheory Set Filter Topology
noncomputable section

theorem variable_bound {α ι E : Type} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {l : Filter ι} [l.IsCountablyGenerated] {F : ι → α → E} {f : α → E}
    {B : ι → α → ℝ} {b : α → ℝ}
    (hf : Integrable f μ) (hF : ∀ᶠ i in l, Integrable (F i) μ)
    (hb : Integrable b μ) (hB : ∀ᶠ i in l, Integrable (B i) μ)
    (hfb : ∀ᵐ t ∂μ, ‖f t‖ ≤ b t) (hFB : ∀ᶠ i in l, ∀ᵐ t ∂μ, ‖F i t‖ ≤ B i t)
    (hf' : ∀ᵐ t ∂μ, Tendsto (fun i => F i t) l (𝓝 (f t)))
    (hb' : ∀ᵐ t ∂μ, Tendsto (fun i => B i t) l (𝓝 (b t)))
    (hi : Tendsto (fun i => ∫ t, B i t ∂μ) l (𝓝 (∫ t, b t ∂μ))) :
    Tendsto (fun i => ∫ t, F i t ∂μ) l (𝓝 (∫ t, f t ∂μ)) := by
  let g (i : ι) (t : α) := max (-b t) (‖F i t - f t‖ - B i t)
  have hg : ∀ᶠ i in l, Integrable (g i) μ := by
    filter_upwards [hF,hB] with i hi' hb''
    exact hb.neg.sup ((hi'.sub hf).norm.sub hb'')
  have hg' : Tendsto (fun i => ∫ t, g i t ∂μ) l (𝓝 (∫ t, -b t ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence b
      (hg.mono fun _ h => h.aestronglyMeasurable) _ hb
    · filter_upwards [hf',hb'] with t ht ht'
      have h := (ht.sub (tendsto_const_nhds (x := f t))).norm.sub ht'
      simpa only [sub_self,norm_zero,zero_sub,max_self] using
        (tendsto_const_nhds (x := -b t)).max h
    · filter_upwards [hFB] with i hi'
      filter_upwards [hi',hfb] with t ht ht'
      rw [Real.norm_eq_abs,abs_le]
      refine ⟨le_max_left _ _,max_le ?_ ?_⟩
      · exact neg_le_self (le_trans (norm_nonneg _) ht')
      · linarith [norm_sub_le (F i t) (f t)]
  have hz := hg'.add hi
  rw [integral_neg,neg_add_cancel] at hz
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [hF,hB,hg] with i hi' hb'' hg''
  rw [← integral_sub hi' hf,← integral_add hg'' hb'']
  apply norm_integral_le_of_norm_le (hg''.add hb'')
  exact Eventually.of_forall fun t => sub_le_iff_le_add.mp (le_max_right _ _)

end
end HeunSpectralTrees.LowRadial
