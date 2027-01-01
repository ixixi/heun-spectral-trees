module

public import HeunSpectralTrees.Selection.GlueImageClosed

@[expose] public section

/-! # Transfer between two physical sectors of the same width -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

structure SectorChart (ξ : Fin (k+1) → ℂ) (Γ : Bool → ℝ → ℂ) where
  edge : AdjacentPair ξ 0 Γ
  l : Fin (k+1)
  B : ℂ → ℂ
  G : ℂ → ℂ
  P : ℂ → ℂ
  hd : SectorDevelopment k (rootPolynomial ξ) 0 (ξ l) (pairSector Γ) B G
  hp : Developed k 0 (ξ l) Γ G P

def AdjacentPair.chart (h : AdjacentPair ξ 0 Γ) : SectorChart ξ Γ := by
  apply Classical.choice
  obtain ⟨l,B,G,hd⟩ := h.development
  obtain ⟨F,K,ha⟩ := apex_chart h.pos h.mark
  obtain ⟨D,hD⟩ := h.apex_lines ha
  obtain ⟨P,hp,_⟩ := hD.developed h ha hd
  exact ⟨h,l,B,G,P,hd,hp⟩

variable {η : Fin (k+1) → ℂ} {Δ : Bool → ℝ → ℂ}
    (c : SectorChart ξ Γ) (d : SectorChart η Δ)

theorem SectorChart.bijective :
    BijOn c.P (pairSector Γ) (modelDomain k (seamWidth Γ)) := by
  have H : MapsTo c.P (pairSector Γ) (modelDomain k (seamWidth Γ)) :=
    fun _ hz ↦ c.hp.onto_model c.edge c.hd hz
  refine ⟨H,?_,?_⟩
  · intro x hx y hy he
    obtain ⟨i,w,hw,he'⟩ := mem_iUnion.mp (H hy)
    exact ExistsUnique.unique (c.hp.single_model c.edge c.hd hw)
      ⟨hx,he.trans he'.symm⟩ ⟨hy,he'.symm⟩
  · intro z hz
    obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp hz
    exact ExistsUnique.exists (c.hp.single_model c.edge c.hd hw)

def SectorChart.transfer (z : ℂ) := Function.invFunOn d.P (pairSector Δ) (c.P z)

theorem SectorChart.transfer_spec (he : seamWidth Γ = seamWidth Δ)
    (hz : z ∈ pairSector Γ) :
    c.transfer d z ∈ pairSector Δ ∧ d.P (c.transfer d z) = c.P z := by
  have h := c.bijective.mapsTo hz
  rw [he] at h
  exact Function.invFunOn_pos (d.bijective.surjOn h)

theorem SectorChart.transfer_analytic (he : seamWidth Γ = seamWidth Δ)
    (hz : z ∈ pairSector Γ) : AnalyticAt ℂ (c.transfer d) z := by
  obtain ⟨hm,ht⟩ := c.transfer_spec d he hz
  obtain ⟨A,ha,_,_,hr⟩ := (d.hp.proper d.edge d.hd).inverse hm ht
  have hc := c.hp.unfolding.analytic _ hz
  apply (ha.comp hc).congr
  filter_upwards [c.edge.open_sector.mem_nhds hz,hc.continuousAt.eventually hr]
    with y hy hy'
  obtain ⟨hy₁,hy₂⟩ := c.transfer_spec d he hy
  exact d.bijective.injOn hy'.1 hy₁ (hy'.2.trans hy₂.symm)

theorem SectorChart.transfer_zero (he : seamWidth Γ = seamWidth Δ) :
    Tendsto (c.transfer d) (𝓝[pairSector Γ] 0) (𝓝 0) := by
  have h := d.edge
  have hk := h.order
  have hl := h.width.1.1
  have hv : ∀ x ∈ closure (pairSector Δ), d.P x = 1 → x = 0 := by
    intro x hx he'
    rcases h.border hx with hy|hy|⟨i,s,hs,rfl⟩
    · obtain ⟨i,w,hw,hw'⟩ := mem_iUnion.mp (d.bijective.mapsTo hy)
      exact (base_avoid hk hl i i hw (le_refl 0)
        (by rw [hw',he',Complex.ofReal_zero,modelMap_zero])).elim
    · exact hy
    rw [d.hp.boundary h d.hd i hs.le] at he'
    have hu := injective hk hl i ((model_base hk hl i _).mpr hs.le)
      ((model_base hk hl i _).mpr (le_refl 0))
      (by rw [he',Complex.ofReal_zero,modelMap_zero])
    exact (hs.ne (Complex.ofReal_injective hu).symm).elim
  apply _root_.tendsto_nhds.mpr
  intro V ho hV
  have hu := (d.hp.proper h d.hd).control ho (y := 1)
    (fun x hx hh ↦ (hv x hx hh).symm ▸ hV)
  filter_upwards [self_mem_nhdsWithin, (c.hp.limit c.edge).eventually hu] with x hx hx'
  obtain ⟨ha,hb⟩ := c.transfer_spec d he hx
  exact hx' _ (subset_closure ha) hb

end HeunSpectralTrees.Selection
