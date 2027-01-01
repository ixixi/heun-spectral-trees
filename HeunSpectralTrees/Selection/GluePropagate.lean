module

public import HeunSpectralTrees.Selection.GlueSeamGerm

@[expose] public section

/-! # Continuation from a real seam to the adjacent part of a half-strip -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

theorem Developed.propagate (hp : Developed k t a Γ G P)
    (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    {V : Set ℂ} (ho : IsOpen V) (hv : Convex ℝ V) (hs : 0 < s) (hsv : (s:ℂ) ∈ V)
    (hF : AnalyticAt ℂ F (s:ℂ)) (he : ∀ᶠ (u : ℝ) in 𝓝 s, F (u:ℂ) = Γ i u)
    (hf : ∀ z ∈ closure (modelHalf k (seamWidth Γ) i) ∩ V, z ≠ 0 → AnalyticAt ℂ F z) :
    ∀ z ∈ closure (modelHalf k (seamWidth Γ) i) ∩ V, z ≠ 0 → physical k Γ P i z = F z := by
  let D := modelHalf k (seamWidth Γ) i
  have hk := h.order
  have hl := h.width.1.1
  obtain ⟨A,ha,_,hg,_⟩ := hp.physical_seam h hd i hs
  have hc : A =ᶠ[𝓝 (s:ℂ)] F := by
    apply real_germ ha hF
    filter_upwards [he,(Complex.continuous_ofReal.tendsto s).eventually hg,
      lt_mem_nhds hs] with u hu hu' hu''
    rw [← hu' ((model_base hk hl i u).mpr (le_of_lt hu'')),physical_real,hu]

  have hopen : IsOpen (D ∩ V) := (half_open hk hl i).inter ho
  have hD : (s:ℂ) ∈ closure D := (model_base hk hl i s).mpr hs.le
  have hsub : D ∩ V ⊆ (closure D ∩ V) \ {0} := by
    intro z hz
    exact ⟨⟨subset_closure hz.1,hz.2⟩,fun e ↦
      (half_sub hk hl i hz.1).2 (congrArg Complex.im e)⟩
  obtain ⟨u,⟨hu,hu'⟩,hu''⟩ := mem_closure_iff_nhds.mp hD _
    ((eventually_eventually_nhds.mpr (hc.and hg)).and
      (show ∀ᶠ z in 𝓝 (s:ℂ), z ∈ V from ho.mem_nhds hsv))
  have hn : physical k Γ P i =ᶠ[𝓝 u] F := by
    filter_upwards [hu,(half_open hk hl i).mem_nhds hu''] with x hx hx'
    exact (hx.2 (subset_closure hx')).trans hx.1
  have ha₁ : AnalyticOnNhd ℂ (physical k Γ P i) (D ∩ V) :=
    fun _ hz ↦ (hp.physical_analytic h hd hz.1).1
  have ha₂ : AnalyticOnNhd ℂ F (D ∩ V) :=
    fun z hz ↦ hf z (hsub hz).1 (hsub hz).2
  have h₀ := ha₁.eqOn_of_preconnected_of_eventuallyEq ha₂
    ((half_convex hk hl i).inter hv).isPreconnected ⟨hu'',hu'⟩ hn
  have hcl : (closure D ∩ V) \ {0} ⊆ closure (D ∩ V) := by
    intro z hz
    apply mem_closure_iff_nhds.mpr
    intro N hN
    obtain ⟨w,⟨hw,hw'⟩,hw''⟩ := mem_closure_iff_nhds.mp hz.1.1 _ (inter_mem hN
      (ho.mem_nhds hz.1.2))
    exact ⟨w,hw,hw'',hw'⟩
  intro z hz hz'
  exact h₀.of_subset_closure (fun x hx ↦
    (hp.continuous_punctured h hd hx.1.1 hx.2).mono (fun _ h ↦ h.1.1))
    (fun x hx ↦ (hf x hx.1 hx.2).continuousAt.continuousWithinAt) hsub hcl ⟨hz,hz'⟩

end HeunSpectralTrees.Selection
