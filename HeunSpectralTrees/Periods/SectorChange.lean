module

public import HeunSpectralTrees.Periods.SectorMass
public import HeunSpectralTrees.Main.FluxLocal
import Mathlib.Tactic.Linarith

/-! # The increase in sector fraction is spectral mass on the moving arc -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Set Geometry MeasureTheory Selection Planar
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {z : ℝ → ℂ} {u : ℝ}
    {γ δ : ℝ → ℝ → ℂ} {μ : ProbabilityMeasure ℂ} {c : ℝ}

def sectorFraction (γ δ : ℝ → ℂ) (σ : ProbabilityMeasure ℂ) :=
  (σ : Measure ℂ).real (openSector γ δ)

theorem sector_variation (hz : AnalyticAt ℝ z u)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k)
    (hp : ∀ᶠ x in 𝓝 u, OrientedPair k Q (z x) (deriv z x) (γ x) (δ x))
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : logKernel μ =ᶠ[𝓝 (z u)] fun w ↦ metricHeight k Q w - c) :
    ∃ U ∈ 𝓝 u, ∀ a b, a < b → Icc a b ⊆ U →
      ∀ σ τ : ProbabilityMeasure ℂ, IsCompact (σ : Measure ℂ).support →
      (∀ᵐ w ∂volume, cauchy σ w ^ k = (w-z a)/Q.eval w) →
      IsCompact (τ : Measure ℂ).support →
      (∀ᵐ w ∂volume, cauchy τ w ^ k = (w-z b)/Q.eval w) →
        (μ : Measure ℂ).real (z '' Icc a b) =
          sectorFraction (γ b) (δ b) τ - sectorFraction (γ a) (δ a) σ ∧
        sectorFraction (γ a) (δ a) σ < sectorFraction (γ b) (δ b) τ := by
  obtain ⟨A,B,_,hf⟩ := oriented_coordinate hz hk hd hQ hm hp
  obtain ⟨U,hU,h⟩ := flux_local hz hk hd hQ hm hp hs he
  obtain ⟨V,hV,hv⟩ := eventually_iff_exists_mem.mp (hf.and hp)
  refine ⟨U ∩ V,inter_mem hU hV,?_⟩
  intro a b hab hu σ τ hσ hσ' hτ hτ'
  have ha := hv a (hu (left_mem_Icc.mpr hab.le)).2
  have hb := hv b (hu (right_mem_Icc.mpr hab.le)).2
  have heq := h a b hab.le (fun _ hx ↦ (hu hx).1)
  rw [sectorFraction,sectorFraction,
    auxiliary_sector_mass hb.2.left hb.2.right hb.2.ne hk hd hQ hm hb.2.regular hτ hτ',
    auxiliary_sector_mass ha.2.left ha.2.right ha.2.ne hk hd hQ hm ha.2.regular hσ hσ',
    ha.2.gap_reverse hk hd hQ hm,hb.2.gap_reverse hk hd hQ hm]
  refine ⟨by linarith,?_⟩
  let f := arcParameter A B (z u) z
  have hc : ContinuousOn f (Icc a b) := fun x hx ↦
    (hv x (hu hx).2).1.1.continuousWithinAt
  have hm' := strictMonoOn_of_deriv_pos (convex_Icc a b) hc
    (fun x hx ↦ (hv x (hu (interior_subset hx)).2).1.2.1)
  have hlt := hm' (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  rw [ha.1.2.2.2,hb.1.2.2.2]
  unfold f at hlt
  linarith [div_lt_div_of_pos_right hlt Real.two_pi_pos]

end HeunSpectralTrees.Periods
