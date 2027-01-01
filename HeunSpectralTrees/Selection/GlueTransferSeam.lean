module

public import HeunSpectralTrees.Selection.GlueTransfer

@[expose] public section

/-! # Agreement of the transfer with the germ prescribed by the two arclength charts -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

variable {η : Fin (k+1) → ℂ} {Δ : Bool → ℝ → ℂ} {H : ℂ → ℂ}
    (c : SectorChart ξ Γ) (d : SectorChart η Δ)

theorem SectorChart.straighten (hs : 0 < s) (hf : lineChart (Γ i) s F) :
    ∀ᶠ y in 𝓝 (Γ i s), y ∈ pairSector Γ →
      c.P y = modelMap k (seamWidth Γ) i (F y) := by
  obtain ⟨A,ha,_,he⟩ :=
    c.hp.unfolding.seam_exact c.edge c.hd (c.hp.limit c.edge) i hs
  filter_upwards [eventually_nhdsWithin_iff.mp he,
    hf.unique ha (c.edge.ray i).2.1] with y hy hy' hh
  rw [hy',hy hh]

theorem SectorChart.transfer_seam (he : seamWidth Γ = seamWidth Δ)
    (hs : 0 < s) (hf : lineChart (Γ i) s F) (hg : lineChart (Δ i) s G)
    (ht : Tendsto H (𝓝 (s:ℂ)) (𝓝 (Δ i s)))
    (hr : ∀ᶠ u in 𝓝 (s:ℂ), G (H u) = u) :
    ∀ᶠ z in 𝓝 (Γ i s), z ∈ pairSector Γ → c.transfer d z = H (F z) := by
  have hu := hf.1.continuousAt.tendsto
  rw [hf.2.2.self_of_nhds] at hu
  have hv := ht.comp hu
  filter_upwards [c.edge.chart_side hs hf, c.straighten hs hf,
    hv.eventually (d.edge.chart_side hs hg), hv.eventually (d.straighten hs hg),
    hu.eventually hr] with y hy hc hy' hd he' hz
  have hm : H (F y) ∈ pairSector Δ :=
    hy'.mpr (show G (H (F y)) ∈ sideHalf i by rw [he']; exact hy.mp hz)
  obtain ⟨hy₁,hy₂⟩ := c.transfer_spec d he hz
  apply d.bijective.injOn hy₁ hm
  simp only [Function.comp_apply] at hd
  rw [hy₂,hc hz,he,hd hm,he']

end HeunSpectralTrees.Selection
