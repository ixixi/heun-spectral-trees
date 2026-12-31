module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# A biholomorphism of the plane fixing the origin is linear
-/

@[expose] public noncomputable section

open Filter Topology Set Metric

namespace HeunSpectralTrees.Selection

open Bornology

theorem entire_linear {F G : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hg : Differentiable ℂ G) (he : Function.LeftInverse G F)
    (he' : Function.LeftInverse F G) (h₀ : F 0 = 0) :
    ∃ a : ℂ, ∀ z, F z = a * z := by
  let H : ℂ ≃ₜ ℂ := ⟨⟨F,G,he,he'⟩,hf.continuous,hg.continuous⟩
  have ht : Tendsto F (cobounded ℂ) (cobounded ℂ) := by
    rw [cobounded_eq_cocompact]
    exact H.isClosedEmbedding.tendsto_cocompact
  have ht' : Tendsto G (cobounded ℂ) (cobounded ℂ) := by
    rw [cobounded_eq_cocompact]
    exact H.symm.isClosedEmbedding.tendsto_cocompact
  have h₁ : G 0 = 0 := (congrArg G h₀.symm).trans (he 0)
  let g : ℂ → ℂ := fun z => (G z⁻¹)⁻¹
  have hz : g 0 = 0 := by simp [g,h₁]
  have ha : AnalyticAt ℂ g 0 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with z (hn : z ≠ 0)
      have hn' : G z⁻¹ ≠ 0 := fun e ↦ inv_ne_zero hn (he'.injective (e.trans h₁.symm))
      exact ((hg z⁻¹).comp z (differentiableAt_id.inv hn)).inv hn'
    rw [continuousAt_iff_punctured_nhds,hz]
    exact tendsto_inv₀_cobounded.comp (ht'.comp tendsto_inv₀_nhdsNE_zero)
  have ht₀ := (continuousAt_dslope_same.mpr ha.differentiableAt).tendsto
  have hd : Differentiable ℂ (dslope F 0) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope univ_mem).mpr hf.differentiableOn)
  have hu : Tendsto (dslope F 0) (cocompact ℂ) (𝓝 (dslope g 0 0)) := by
    rw [← cobounded_eq_cocompact]
    apply (ht₀.comp (tendsto_inv₀_cobounded.comp ht)).congr'
    filter_upwards [eventually_ne_cobounded (0:ℂ)] with z hn
    have hn' : F z ≠ 0 := fun e ↦ hn (he.injective (e.trans h₀.symm))
    change dslope g 0 (F z)⁻¹ = dslope F 0 z
    rw [dslope_of_ne g (inv_ne_zero hn'),dslope_of_ne F hn,slope,slope,hz,h₀]
    simp only [g,inv_inv,he z,vsub_eq_sub,sub_zero,smul_eq_mul,mul_comm]
  refine ⟨dslope g 0 0,fun z ↦ ?_⟩
  have hh := sub_smul_dslope F 0 z
  rw [hd.eq_const_of_tendsto_cocompact hu,h₀,sub_zero,sub_zero,smul_eq_mul,mul_comm] at hh
  exact hh.symm

end HeunSpectralTrees.Selection
