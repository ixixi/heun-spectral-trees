module

public import HeunSpectralTrees.Selection.GluePhysicalApex
public import HeunSpectralTrees.Selection.GluePhysicalEnd
public import HeunSpectralTrees.Selection.GlueAlign

@[expose] public section

/-! # Construction of an actual half-strip and both of its end models -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

open HeunSpectralTrees.Finite HeunSpectralTrees.Finite.High.Strip

theorem Developed.continuous_half (hp : Developed k 0 a Γ G P) (h : AdjacentPair ξ 0 Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) 0 a (pairSector Γ) B G) (i : Bool) :
    ContinuousOn (physical k Γ P i) (closure (modelHalf k (seamWidth Γ) i)) := by
  intro w hw
  by_cases he : w = 0
  · subst w
    obtain ⟨g,hg,he⟩ := hp.apex_model h hd i
    have ht := hg.1.continuousAt.tendsto.comp (power_tendsto h.pos)
    rw [hg.2.1] at ht
    change Tendsto _ _ _
    have hz : physical k Γ P i 0 = 0 := by simp [physical,(h.ray i).1 _ le_rfl]
    rw [hz]
    exact (ht.mono_left nhdsWithin_le_nhds).congr' (he.mono fun _ hz ↦ hz.symm)
  exact hp.continuous_punctured h hd hw he

theorem Developed.end_models (hp : Developed k 0 a Γ G P) (h : AdjacentPair ξ 0 Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) 0 a (pairSector Γ) B G) (i : Bool) :
    Models k (closure (modelHalf k (seamWidth Γ) i) \ {0}) (physical k Γ P i) := by
  obtain ⟨g,hg,he⟩ := hp.apex_model h hd i
  obtain ⟨f,hf,hh⟩ := hp.cylinder_model h hd i
  refine ⟨⟨g,hg,he.filter_mono (nhdsWithin_mono _ sdiff_subset)⟩,f,hf,?_⟩
  unfold endOf
  filter_upwards [hh.filter_mono inf_le_left,
    (show ∀ᶠ z in rightEnd ⊓ 𝓟 (closure (modelHalf k (seamWidth Γ) i) \ {0}),
      z ∈ closure (modelHalf k (seamWidth Γ) i) \ {0} from
      mem_inf_of_right (mem_principal_self _))] with z hz hz'
  exact hz hz'.1

theorem Developed.open_half (hp : Developed k 0 a Γ G P) (h : AdjacentPair ξ 0 Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) 0 a (pairSector Γ) B G) (i : Bool) :
    OpenHalf k (bothTips k (seamWidth Γ) i) (modelHalf k (seamWidth Γ) i)
      (physical k Γ P i) (pairSector Γ) := by
  have hk := h.order
  have hl := h.width.1.1
  refine ⟨fun _ hz ↦ (hp.physical_analytic h hd hz).1.differentiableAt.differentiableWithinAt,
    hp.continuous_half h hd i,hp.physical_injective h hd i,
    fun _ hz ↦ (hp.physical_in h hd (half_sub hk hl i hz)).1,?_,hp.end_models h hd i⟩
  intro u hu
  apply hp.physical_extension h hd (model_edge hk hl i u ⟨hu.1,hu.2.le⟩)
  intro he
  apply hu.2.ne
  exact Complex.ofReal_injective (mul_right_cancel₀ (bothTips_ne hk hl i)
    (he.trans (by rw [Complex.ofReal_one,one_mul])))

end HeunSpectralTrees.Selection
