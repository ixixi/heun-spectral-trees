module

public import HeunSpectralTrees.Selection.GlueBorder

/-!
# Pulling the radius back to the initial wedge
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a D : ℂ}
    {Γ : Bool → ℝ → ℂ} {B G K F : ℂ → ℂ}

theorem exp_leftEnd : Tendsto Complex.exp leftEnd (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Complex.norm_exp]
  exact Real.tendsto_exp_atBot.comp (show Tendsto Complex.re leftEnd atBot from tendsto_comap)

theorem ApexLines.radius_model (h : ApexLines k F G Γ D) (hγ : AdjacentPair ξ t Γ)
    (ha : ApexChart ξ t F G)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B K) :
    ∀ᶠ w in leftEnd, w.im ∈ Ioo 0 (flatGap k) →
      wedgeInverse k G D w ∈ pairSector Γ ∧
      AnalyticAt ℂ (wedgeInverse k G D) w ∧
      tipRadius k a K (wedgeInverse k G D w) = ‖Complex.exp w - wedgeTip k (seamWidth Γ)‖ := by
  obtain ⟨R,hf,hm⟩ := h.apex_band hγ ha hd
  have hc := (h.apex_constant hγ ha hd (hγ.constants hd)).2
  filter_upwards [hc,(show Tendsto Complex.re leftEnd atBot from tendsto_comap).eventually
    (eventually_lt_atBot R)] with w hw hw' hi
  have hz := hm (show w ∈ leftBand R 0 (flatGap k) from ⟨hw',hi⟩)
  refine ⟨hz,(hf w hw').1,?_⟩
  rw [hd.radius_pull hγ.pos hz (hf w hw'),Complex.deriv_exp,hw hi]

theorem AdjacentPair.radius_apex (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B K) :
    Tendsto (tipRadius k a K) (𝓝[pairSector Γ] t)
      (𝓝 ‖(0:ℂ) - wedgeTip k (seamWidth Γ)‖) := by
  obtain ⟨F,G,ha⟩ := apex_chart h.pos h.mark
  obtain ⟨D,hD⟩ := h.apex_lines ha
  obtain ⟨ht,he⟩ := hD.apex_cover h ha hd
  apply ((exp_leftEnd.comp ht).sub tendsto_const_nhds).norm.congr'
  filter_upwards [he,ht.eventually (hD.radius_model h ha hd)] with z hz hz'
  exact (hz' hz.2).2.2.symm.trans (congrArg (tipRadius k a K) hz.1)

end HeunSpectralTrees.Selection
