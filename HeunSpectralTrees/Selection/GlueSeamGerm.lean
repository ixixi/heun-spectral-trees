module

public import HeunSpectralTrees.Selection.GlueInverseSeam
public import HeunSpectralTrees.Selection.GlueInverseLocal

@[expose] public section

/-! # A seam as a germ of the inverse chart -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

theorem Developed.continuous_punctured (hp : Developed k t a Γ G P)
    (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hw : w ∈ closure (modelHalf k (seamWidth Γ) i)) (hne : w ≠ 0) :
    ContinuousWithinAt (physical k Γ P i) (closure (modelHalf k (seamWidth Γ) i)) w := by
  by_cases he : w.im = 0
  · have he' : (w.re:ℂ) = w := Complex.ext rfl he.symm
    have hs := (model_base h.order h.width.1.1 i w.re).mp (by rwa [he'])
    have hs' : 0 < w.re := hs.lt_of_ne (fun hz ↦ hne
      (he'.symm.trans (by rw [← hz,Complex.ofReal_zero])))
    obtain ⟨A,ha,_,hh,_⟩ := hp.physical_seam h hd i hs'
    rw [he'] at ha hh
    exact ha.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem
      (eventually_nhdsWithin_iff.mpr hh) hw
  exact hp.physical_continuous_side h hd ⟨hw,he⟩

theorem real_germ {A C : ℂ → ℂ} (ha : AnalyticAt ℂ A (s:ℂ)) (hc : AnalyticAt ℂ C (s:ℂ))
    (he : ∀ᶠ (u : ℝ) in 𝓝 s, A (u:ℂ) = C (u:ℂ)) :
    A =ᶠ[𝓝 (s:ℂ)] C := by
  apply (ha.frequently_eq_iff_eventually_eq hc).mp
  intro hn
  have ht : Tendsto (fun u : ℝ ↦ (u:ℂ)) (𝓝[>] s) (𝓝[≠] (s:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact fun e ↦ (show s < u from hu).ne' (Complex.ofReal_injective e)
  obtain ⟨u,hu,hu'⟩ := ((ht.eventually hn).and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact hu hu'

end HeunSpectralTrees.Selection
