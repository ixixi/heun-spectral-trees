module

public import HeunSpectralTrees.Selection.GlueRealModels
public import HeunSpectralTrees.Selection.GluePropagate

@[expose] public section

/-! # Exact reciprocal exponential model at the outer end -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

open HeunSpectralTrees.Finite.High.Strip

theorem exp_right_end : Tendsto (fun z : ℂ ↦ Complex.exp (-z)) rightEnd (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr ?_,Eventually.of_forall
    fun z ↦ Complex.exp_ne_zero _⟩
  have hr : Tendsto Complex.re rightEnd atTop := tendsto_comap
  simp only [Complex.norm_exp,Complex.neg_re]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hr)

theorem Developed.cylinder_model (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G) (i : Bool) :
    ∃ g, Simple g ∧ ∀ᶠ w in rightEnd,
      w ∈ closure (modelHalf k (seamWidth Γ) i) →
      physical k Γ P i w = (g (Complex.exp (-w)))⁻¹ := by
  obtain ⟨g,hg,he⟩ := h.real_cylinder i
  let A := fun z : ℂ ↦ (g (Complex.exp (-z)))⁻¹
  have hA : ∀ᶠ z in rightEnd, AnalyticAt ℂ A z := by
    filter_upwards [exp_right_end.eventually hg.near,
      exp_right_end.eventually (hg.1.eventually_analyticAt.filter_mono nhdsWithin_le_nhds)]
      with z hz hz'
    exact (hz'.comp (f := fun w : ℂ ↦ Complex.exp (-w)) analyticAt_id.neg.cexp').inv hz
  obtain ⟨R,hR⟩ := eventually_atTop.mp (eventually_comap.mp hA)
  obtain ⟨T,hT⟩ := eventually_atTop.mp he
  obtain ⟨u,hu⟩ := exists_gt (max R (max T 0))
  obtain ⟨hr,ht,hu'⟩ := (show R < u ∧ T < u ∧ 0 < u by simpa [max_lt_iff] using hu)

  let V := {z : ℂ | R < z.re}
  have hv : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hs : (u:ℂ) ∈ V := hr
  have ha (w) (hw : w ∈ V) : AnalyticAt ℂ A w :=
    hR w.re (le_of_lt hw) w rfl
  have he' : ∀ᶠ (y : ℝ) in 𝓝 u, A y = Γ i y := by
    filter_upwards [lt_mem_nhds ht] with y hy
    exact hT y hy.le
  have hc := hp.propagate h hd hv (convex_halfSpace_re_gt R) hu' hs (ha _ hs) he'
    (fun z hz _ ↦ ha z hz.2)
  refine ⟨g,hg,?_⟩
  filter_upwards [(show Tendsto Complex.re rightEnd atTop from tendsto_comap).eventually
    (eventually_gt_atTop (max R 0))] with w hw hw'
  have hs' : R < w.re ∧ 0 < w.re := max_lt_iff.mp hw
  exact hc w ⟨hw',hs'.1⟩ (fun hh ↦ hs'.2.ne' (congrArg Complex.re hh))

end HeunSpectralTrees.Selection
