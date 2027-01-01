module

public import HeunSpectralTrees.Selection.GlueSeamGerm

@[expose] public section

/-! # The inverse differential equation on the open half-strip -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

theorem Developed.physical_power (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hw : w ∈ modelHalf k (seamWidth Γ) i) :
    (physical k Γ P i w-t) * deriv (physical k Γ P i) w ^ k =
      (rootPolynomial ξ).eval (physical k Γ P i w) := by
  let A := physical k Γ P i
  let D := modelHalf k (seamWidth Γ) i
  let f := fun z ↦ (A z-t) * deriv A z ^ k
  let g := fun z ↦ (rootPolynomial ξ).eval (A z)
  have ha : AnalyticOnNhd ℂ A D := fun z hz ↦ (hp.physical_analytic h hd hz).1
  have hf : AnalyticOnNhd ℂ f D :=
    fun z hz ↦ ((ha z hz).sub analyticAt_const).mul ((ha z hz).deriv.pow _)
  have hg : AnalyticOnNhd ℂ g D := by
    intro z hz
    simp only [g,eval_rootPolynomial]
    apply Finset.analyticAt_fun_prod
    exact fun _ _ ↦ (ha z hz).sub analyticAt_const
  have hk := h.order
  have hl := h.width.1.1
  obtain ⟨J,_,_,he,hj⟩ := hp.physical_seam h hd i zero_lt_one
  have h₁ : ∀ᶠ z in 𝓝 (((1:ℝ):ℂ)), z ∈ D → f z = g z := by
    filter_upwards [eventually_eventually_nhds.mpr he,hj] with z hz hz' hu
    have hh : A =ᶠ[𝓝 z] J := by
      filter_upwards [hz,(half_open hk hl i).mem_nhds hu] with y hy hy'
      exact hy (subset_closure hy')
    unfold f g
    rw [hh.self_of_nhds,hh.deriv_eq]
    simpa using hz'.2.2.2.2.2

  have hbase := (model_base hk hl i 1).mpr zero_le_one
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hbase _
    (eventually_eventually_nhds.mpr h₁)
  have heq : f =ᶠ[𝓝 z] g := by
    filter_upwards [hz,(half_open hk hl i).mem_nhds hz'] with y hy hy'
    exact hy hy'
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (half_convex hk hl i).isPreconnected
    hz' heq hw

end HeunSpectralTrees.Selection
