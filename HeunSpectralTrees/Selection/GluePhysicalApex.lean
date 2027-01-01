module

public import HeunSpectralTrees.Selection.GlueRealModels
public import HeunSpectralTrees.Selection.GluePropagate

@[expose] public section

/-! # The same simple power model holds on all of the closed initial half-strip -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

open HeunSpectralTrees.Finite.High.Strip

theorem half_slit (hk : 2 ≤ k) (hl : 0 < L) (i : Bool)
    (hw : w ∈ closure (modelHalf k L i)) (hne : w ≠ 0) : w ∈ Complex.slitPlane := by
  by_cases he : w.im = 0
  · have h : (w.re:ℂ) = w := Complex.ext rfl he.symm
    have hs := (model_base hk hl i w.re).mp (by rwa [h])
    exact Or.inl (hs.lt_of_ne (fun e ↦ hne (h.symm.trans (by rw [← e,Complex.ofReal_zero]))))
  exact Or.inr he

theorem apexPower_pos (hk : 0 < k) : 0 < (apexPower k).re := by
  rw [apexPower_eq,Complex.ofReal_re]
  exact stretch_pos hk

theorem power_tendsto (hk : 0 < k) :
    Tendsto (fun w : ℂ ↦ w ^ apexPower k) (𝓝 0) (𝓝 0) := by
  have hn : apexPower k ≠ 0 :=
    fun he ↦ (apexPower_pos hk).ne' (congrArg Complex.re he)
  have ht := (Complex.continuousAt_cpow_const_of_re_pos (z := (0:ℂ))
    (Or.inl le_rfl) (apexPower_pos hk)).tendsto
  rwa [Complex.zero_cpow hn] at ht

theorem Developed.apex_model (hp : Developed k 0 a Γ G P) (h : AdjacentPair ξ 0 Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) 0 a (pairSector Γ) B G)
    (i : Bool) :
    ∃ g, Simple g ∧ ∀ᶠ w in 𝓝[closure (modelHalf k (seamWidth Γ) i)] 0,
      physical k Γ P i w = g (w ^ apexPower k) := by
  obtain ⟨g,hg,he⟩ := h.real_apex i
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp
    ((power_tendsto h.pos).eventually hg.1.eventually_analyticAt)

  let S := closure (modelHalf k (seamWidth Γ) i) ∩ ball (0:ℂ) r
  let A := fun z : ℂ ↦ g (z ^ apexPower k)
  have ha (z) (hz : z ∈ S) (hn : z ≠ 0) : AnalyticAt ℂ A z :=
    (hb z hz.2).comp (f := fun w : ℂ ↦ w ^ apexPower k) (analyticAt_id.cpow analyticAt_const
      (half_slit h.order h.width.1.1 i hz.1 hn))
  obtain ⟨u,⟨hu,hu'⟩,hh⟩ :=
    ((show ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo 0 r from Ioo_mem_nhdsGT hr).and
      (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp he) |>.filter_mono
        nhdsWithin_le_nhds)).exists
  have hs : (u:ℂ) ∈ ball (0:ℂ) r := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu]
    exact hu'
  have h₁ : (u:ℂ) ∈ S := ⟨(model_base h.order h.width.1.1 i u).mpr hu.le,hs⟩
  have h₂ : ∀ᶠ (x : ℝ) in 𝓝 u, A x = Γ i x := by
    filter_upwards [hh,lt_mem_nhds hu] with x hx hx'
    exact hx hx'
  have hp' := hp.propagate h hd isOpen_ball (convex_ball _ _) hu hs
    (ha u h₁ (Complex.ofReal_ne_zero.mpr hu.ne')) h₂ ha
  refine ⟨g,hg,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0:ℂ) hr)] with z hz hz'
  by_cases hn : z = 0
  · have hn' : apexPower k ≠ 0 :=
      fun he ↦ (apexPower_pos h.pos).ne' (congrArg Complex.re he)
    subst z
    simp [physical,(h.ray i).1 _ le_rfl,Complex.zero_cpow hn',hg.2.1]
  exact hp' z ⟨hz,hz'⟩ hn

end HeunSpectralTrees.Selection
