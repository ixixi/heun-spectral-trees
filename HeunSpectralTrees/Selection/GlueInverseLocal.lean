module

public import HeunSpectralTrees.Selection.GlueModelLift

@[expose] public section

/-! # Analytic continuation of the inverse at side points away from the tip -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

theorem Developed.physical_branch (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hw : w ∈ modelSide k (seamWidth Γ) i) :
    let M := modelMap k (seamWidth Γ) i
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (M w) ∧ deriv g (M w) ≠ 0 ∧
      ∀ᶠ z in 𝓝[closure (modelHalf k (seamWidth Γ) i)] w, physical k Γ P i z = g (M z) := by
  let M := modelMap k (seamWidth Γ) i
  have hh := hp.proper h hd
  obtain ⟨hz,he⟩ := hp.physical_in h hd hw
  obtain ⟨g,hg,hg₀,h₁,h₂⟩ := hh.inverse hz he
  have hn : deriv g (M w) ≠ 0 := by
    have hp' := (hh.regular _ hz).1
    rw [← hg₀] at hp'
    have hd' := hp'.differentiableAt.hasDerivAt.comp (M w) hg.differentiableAt.hasDerivAt
    have ht : P ∘ g =ᶠ[𝓝 (M w)] id := h₂.mono fun _ hz ↦ hz.2
    exact right_ne_zero_of_mul ((hd'.unique
      ((hasDerivAt_id _).congr_of_eventuallyEq ht)).trans_ne one_ne_zero)
  refine ⟨g,hg,hn,?_⟩
  have hc := (cont h.order h.width.1.1 i) _ hw.1
  filter_upwards [hc.tendsto.eventually h₂,self_mem_nhdsWithin,
    (Complex.continuous_im.continuousAt.eventually_ne hw.2).filter_mono nhdsWithin_le_nhds]
    with y hy hy' hy₀
  exact hp.physical_eq h hd ⟨hy',hy₀⟩ hy.1 hy.2

theorem Developed.physical_continuous_side (hp : Developed k t a Γ G P)
    (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hw : w ∈ modelSide k (seamWidth Γ) i) :
    ContinuousWithinAt (physical k Γ P i) (closure (modelHalf k (seamWidth Γ) i)) w := by
  obtain ⟨g,hg,_,he⟩ := hp.physical_branch h hd hw
  have hh := hg.continuousAt.comp_continuousWithinAt ((cont h.order h.width.1.1 i) _ hw.1)
  exact hh.congr_of_eventuallyEq_of_mem he hw.1

theorem Developed.physical_extension (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hw : w ∈ modelSide k (seamWidth Γ) i)
    (hne : w ≠ bothTips k (seamWidth Γ) i) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A w ∧ deriv A w ≠ 0 ∧
      ∀ᶠ z in 𝓝 w, z ∈ closure (modelHalf k (seamWidth Γ) i) → A z = physical k Γ P i z := by
  obtain ⟨g,hg,hn,he⟩ := hp.physical_branch h hd hw
  obtain ⟨hm,hne'⟩ := regular h.order h.width.1.1 i hw.1 hne
  refine ⟨_,hg.comp hm,?_,eventually_nhdsWithin_iff.mp (he.mono fun _ hz ↦ hz.symm)⟩
  rw [(hg.differentiableAt.hasDerivAt.comp w hm.differentiableAt.hasDerivAt).deriv]
  exact mul_ne_zero hn hne'

theorem half_avoids_tip (hk : 2 ≤ k) (hl : 0 < L) (i : Bool) :
    bothTips k L i ∉ modelHalf k L i := by
  intro hh
  apply Finite.Model.separate hk hl i hh (model_tip hk hl (!i)).1
  rw [modelMap_tip hk hl,modelMap_tip hk hl]

theorem Developed.physical_analytic (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hw : w ∈ modelHalf k (seamWidth Γ) i) :
    AnalyticAt ℂ (physical k Γ P i) w ∧ deriv (physical k Γ P i) w ≠ 0 := by
  have hk := h.order
  have hl := h.width.1.1
  obtain ⟨A,ha,hn,he⟩ := hp.physical_extension h hd (half_sub hk hl i hw)
    (ne_of_mem_of_not_mem hw (half_avoids_tip hk hl i))
  have hh : physical k Γ P i =ᶠ[𝓝 w] A := by
    filter_upwards [he,(half_open hk hl i).mem_nhds hw] with z hz hz'
    exact (hz (subset_closure hz')).symm
  exact ⟨ha.congr hh.symm,hh.deriv_eq.trans_ne hn⟩

end HeunSpectralTrees.Selection
