module

public import HeunSpectralTrees.Selection.GlueDevelop
public import HeunSpectralTrees.Selection.GlueRim
public import HeunSpectralTrees.Selection.GlueGlobal

@[expose] public section

/-! # Holomorphic continuation across the positive real seams -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

open HeunSpectralTrees.Finite

variable {X Y : Fin (k+1) → ℂ} {γ δ : Fin (k+1) → ℝ → ℂ}
    {j l : Fin (k+1)}

variable (h : MatchedFans X Y γ δ)
include h

theorem MatchedFans.plane_seam (j : Fin (k+1)) (hs : 0 < s) :
    AnalyticAt ℂ h.plane (γ j s) := by
  let l := j-1
  let c := (h.source.adjacent j).chart
  let d := (h.target.adjacent j).chart
  let e := (h.source.adjacent l).chart
  let f := (h.target.adjacent l).chart
  obtain ⟨F,hf,_,_⟩ := c.edge.seam_chart c.hd false hs
  obtain ⟨G,hg,_,_⟩ := d.edge.seam_chart d.hd false hs
  change lineChart (γ j) s F at hf
  change lineChart (δ j) s G at hg
  have hf' : lineChart (pairAt γ l true) s F := by simpa [pairAt,l] using hf
  have hg' : lineChart (pairAt δ l true) s G := by simpa [pairAt,l] using hg
  let H := hg.1.hasStrictDerivAt.localInverse G _ (δ j s) hg.2.1
  have ha : AnalyticAt ℂ H (s:ℂ) := hg.2.2.self_of_nhds ▸ hg.1.analyticAt_localInverse hg.2.1
  have hl : ∀ᶠ y in 𝓝 (δ j s), H (G y) = y :=
    hg.1.hasStrictDerivAt.eventually_left_inverse hg.2.1
  have hr : ∀ᶠ y in 𝓝 (s:ℂ), G (H y) = y :=
    hg.2.2.self_of_nhds ▸ hg.1.hasStrictDerivAt.eventually_right_inverse hg.2.1
  have hv : H s = δ j s := hg.2.2.self_of_nhds ▸ hl.self_of_nhds
  have ht := ha.continuousAt.tendsto
  rw [hv] at ht
  have ht' : Tendsto H (𝓝 (s:ℂ)) (𝓝 (pairAt δ l true s)) := by simpa [pairAt,l] using ht
  have hh := c.transfer_seam d (h.width j) (i := false) hs hf hg ht hr
  have hh' := e.transfer_seam f (h.width l) hs hf' hg' ht' hr
  have h₀ := c.edge.chart_side (i := false) hs hf
  have h₁ := e.edge.chart_side hs hf'
  rw [show pairAt γ l true = γ j by simp [pairAt,l]] at h₁ hh'
  have htR : Tendsto (fun z ↦ (F z).re) (𝓝 (γ j s)) (𝓝 s) := by
    simpa only [hf.2.2.self_of_nhds,Complex.ofReal_re,Function.comp_def] using (Complex.continuous_re.tendsto _).comp hf.1.continuousAt.tendsto
  have hi : ∀ᶠ y in 𝓝 (γ j s), F (γ j (F y).re) = (F y).re := htR.eventually hf.2.2
  have hii : ∀ᶠ y in 𝓝 (γ j s), H ((F y).re:ℂ) = δ j (F y).re := by
    refine htR.eventually (show ∀ᶠ u : ℝ in 𝓝 s, H (u:ℂ) = δ j u from ?_)
    filter_upwards [hg.2.2,(h.target.ray j).2.1.continuousAt.eventually hl] with u hu hu'
    rwa [hu] at hu'
  have hinv := hf.1.hasStrictDerivAt.eventually_left_inverse hf.2.1
  apply ((show AnalyticAt ℂ H (F (γ j s)) by rw [hf.2.2.self_of_nhds]; exact ha).comp hf.1).congr
  filter_upwards [hh,hh',h₀,h₁,hi,hii,hinv,
    ((h.source.ray j).2.1.continuousAt.tendsto.comp htR).eventually hinv,
    htR.eventually (lt_mem_nhds hs)] with y h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  rcases lt_trichotomy (F y).im 0 with hy|hy|hy
  · have hy' := h₅.mpr hy
    exact (h₃ hy').symm.trans (h.plane_inside hy').symm
  · have ha' : ((F y).re:ℂ) = F y := Complex.ext rfl hy.symm
    have hb : γ j (F y).re = y := by
      simpa only [Function.comp_apply,h₆,ha',h₈] using h₉.symm
    exact (congrArg H ha'.symm).trans
      (h₇.trans ((h.plane_on_ray j h₁₀.le).symm.trans (congrArg h.plane hb)))
  · have hy' := h₄.mpr hy
    exact (h₂ hy').symm.trans (h.plane_inside hy').symm

end HeunSpectralTrees.Selection
