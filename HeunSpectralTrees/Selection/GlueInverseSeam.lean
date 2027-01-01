module

public import HeunSpectralTrees.Selection.GlueModelLift

@[expose] public section

/-! # Reaching every regular seam point from inside the model -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

theorem modelSide_sign (hk : 2 ≤ k) (hl : 0 < L)
    (hw : w ∈ modelSide k L i) : w ∈ sideHalf i := by
  rw [modelSide,half_eq hk hl,drop_real (tip_im hk hl i)] at hw
  have hh : 0 < w.im / (bothTips k L i).im := hw.2
  have ht := bothTips_side hk hl i
  cases i
  · exact (div_pos_iff_of_pos_right (show 0 < (bothTips k L false).im from ht)).mp hh
  · exact ((div_pos_iff.mp hh).resolve_left (fun h ↦ h.2.not_ge (show (bothTips k L true).im < 0 from ht).le)).1

theorem Developed.physical_seam (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (i : Bool) (hs : 0 < s) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A (s:ℂ) ∧ A s = Γ i s ∧
      (∀ᶠ z in 𝓝 (s:ℂ), z ∈ closure (modelHalf k (seamWidth Γ) i) →
        physical k Γ P i z = A z) ∧
      ∀ᶠ z in 𝓝 (s:ℂ), flatImage k (rootPolynomial ξ) t A id z := by
  obtain ⟨F,hf,hflat,hc⟩ := hp.unfolding.seam_exact h hd (hp.limit h) i hs
  let x := Γ i s
  let A := hf.1.hasStrictDerivAt.localInverse F _ x hf.2.1
  have ha : AnalyticAt ℂ A (s:ℂ) := hf.2.2.self_of_nhds ▸ hf.1.analyticAt_localInverse hf.2.1
  have hl : ∀ᶠ y in 𝓝 x, A (F y) = y := hf.1.hasStrictDerivAt.eventually_left_inverse hf.2.1
  have hr : ∀ᶠ y in 𝓝 (s:ℂ), F (A y) = y :=
    hf.2.2.self_of_nhds ▸ hf.1.hasStrictDerivAt.eventually_right_inverse hf.2.1
  have hv : A s = x := hf.2.2.self_of_nhds ▸ hl.self_of_nhds
  have ht := ha.continuousAt.tendsto
  rw [hv] at ht
  refine ⟨A,ha,hv,?_,?_⟩

  · have hreal : Tendsto Complex.re (𝓝 (s:ℂ)) (𝓝 s) := by
      simpa only [Complex.ofReal_re] using Complex.continuous_re.tendsto (s:ℂ)
    filter_upwards [hr,ht.eventually (h.chart_side hs hf),
      ht.eventually (eventually_nhdsWithin_iff.mp hc),hreal.eventually hf.2.2,
      ((h.ray i).2.1.continuousAt.tendsto.comp hreal).eventually hl]
      with z hz hz' h₁ h₂ h₃ hu
    by_cases he : z.im = 0
    · have he' : (z.re:ℂ) = z := Complex.ext rfl he.symm
      change A (F (Γ i z.re)) = Γ i z.re at h₃
      rw [h₂,he'] at h₃
      rw [physical,ite_eq_left he]
      exact h₃.symm
    have hm : z ∈ modelSide k (seamWidth Γ) i := ⟨hu,he⟩
    have h₄ := hz'.mpr (by rw [hz]; exact modelSide_sign h.order h.width.1.1 hm)
    exact hp.physical_eq h hd hm h₄ (by rw [h₁ h₄,hz])
  · filter_upwards [ha.eventually_analyticAt,ht.eventually hflat,
      eventually_eventually_nhds.mpr hr] with z hz hz' he
    have hh := hz'.2.2.1.differentiableAt.hasDerivAt.comp z hz.differentiableAt.hasDerivAt
    have heq : F ∘ A =ᶠ[𝓝 z] id := he
    have hv' := hh.unique ((hasDerivAt_id _).congr_of_eventuallyEq heq)
    have hu := congrArg (· ^ k) hv'
    rw [mul_pow,hz'.2.2.2,div_mul_eq_mul_div,one_pow,div_eq_iff hz'.2.1,one_mul] at hu
    exact ⟨hz,analyticAt_id,hz'.1,hz'.2.1,by simp,by simpa using hu⟩

end HeunSpectralTrees.Selection
