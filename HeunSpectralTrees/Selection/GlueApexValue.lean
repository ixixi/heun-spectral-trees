module

public import HeunSpectralTrees.Selection.GlueMapPower
public import HeunSpectralTrees.Selection.GlueMapLine

/-!
# Selecting the unique normalized root at the apex
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a D : ℂ}
    {Γ : Bool → ℝ → ℂ} {B G P F K : ℂ → ℂ}

theorem ApexLines.unfold_power (h : ApexLines k F G Γ D) (hγ : AdjacentPair ξ t Γ)
    (ha : ApexChart ξ t F G)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B K)
    (hp : Unfolding k a (seamWidth Γ) (pairSector Γ) K P) :
    let g := wedgeInverse k G D
    let M := modelMap k (seamWidth Γ) false
    ∀ᶠ w in leftEnd, w.im ∈ Ioo 0 (flatGap k) →
      P (g w) ^ (k-1) = M (Complex.exp w) ^ (k-1) ∧
      AnalyticAt ℂ P (g w) ∧ AnalyticAt ℂ g w ∧
      AnalyticAt ℂ M (Complex.exp w) ∧ M (Complex.exp w) ≠ 0 := by
  let M := modelMap k (seamWidth Γ) false
  have hm : AnalyticAt ℂ M 0 ∧ M 0 ≠ 0 := by
    simpa only [Complex.ofReal_zero] using modelMap_on_line hγ.order hγ.width.1.1 false 0

  have hh := (h.apex_constant hγ ha hd (hγ.constants hd)).2
  filter_upwards [hh,h.radius_model hγ ha hd,ha.flat hγ.pos hγ.mark h.1,
    exp_leftEnd.eventually hm.1.eventually_analyticAt,
    exp_leftEnd.eventually (hm.1.continuousAt.eventually_ne hm.2)]
    with w hw hw' hw'' hv hv' hi
  obtain ⟨hz,hg,_⟩ := hw' hi
  refine ⟨hp.model_power hγ.order hγ.width.1.1 hz false ?_,hp.analytic _ hz,hg,hv,hv'⟩
  have he := hd.power_pull hγ.pos hz hw''
  rw [(Complex.hasDerivAt_exp w).deriv,hw hi] at he
  exact he

end HeunSpectralTrees.Selection
