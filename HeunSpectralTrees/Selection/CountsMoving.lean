module

public import HeunSpectralTrees.Selection.CountsTurn
public import HeunSpectralTrees.Selection.SectorProjection

/-!
# Stability of the sector on compact subsets of the open sides
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open MeasureTheory HeunSpectralTrees.Periods
open scoped Real Classical

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {μ : ProbabilityMeasure ℂ}

variable {E : Type*} [TopologicalSpace E] {p : E} {A B : E → ℝ → ℂ} {a b : E → ℂ}

theorem different_turns (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hne : γ ≠ δ) (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) {w : ℂ} (hg : w ∉ range γ) (hf : w ∉ range δ) :
    turnValue γ w ≠ turnValue δ w := by
  intro h
  have h₁ := turnValue_phase hγ hk hd hQ hm hg
  rw [h,turnValue_phase hδ hk hd hQ hm hf] at h₁
  have h₂ : unitDirection (t-w) ≠ 0 := by
    have hu : t-w ≠ 0 := sub_ne_zero.mpr (fun e ↦ hg ⟨0,(hγ.1 _ le_rfl).trans e⟩)
    exact div_ne_zero hu (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))
  exact hne (hγ.eq_of_terminal hδ hk hd hQ hm ((div_left_inj' h₂).mp h₁.symm))

theorem RayMotion.compact_inside (h : RayMotion A p γ a) (h' : RayMotion B p δ b)
    (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ openSector γ δ) :
    ∀ᶠ q in 𝓝 p, K ⊆ openSector (A q) (B q) := by
  apply hK.eventually_forall_of_forall_eventually (P:=fun q z ↦ z ∈ openSector (A q) (B q))
  intro w hw
  obtain ⟨hg,hf,hw'⟩ := hsub hw
  obtain ⟨h₁,h₂⟩ := h.turn hγ hk hd hQ hm hg
  obtain ⟨h₃,h₄⟩ := h'.turn hδ hk hd hQ hm hf
  filter_upwards [h₁,h₃,h₄.eventually_lt h₂ hw'] with q hq hq' hq''
  exact ⟨hq,hq',hq''⟩

theorem RayMotion.measure_limit (h : RayMotion A p γ a) (h' : RayMotion B p δ b)
    (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ) (hne : γ ≠ δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z)
    {μs : ℕ → ProbabilityMeasure ℂ} (hw : Tendsto μs atTop (𝓝 μ))
    {u : ℕ → E} (hu : Tendsto u atTop (𝓝 p)) :
    Tendsto (fun i ↦ (μs i : Measure ℂ) (openSector (A (u i)) (B (u i)))) atTop
      (𝓝 ((μ : Measure ℂ) (openSector γ δ))) := by
  apply tendsto_of_le_liminf_of_limsup_le
  · rw [← (isOpen_openSector hγ hδ hk hd hQ hm).interior_eq]
    exact liminf_moving_domain hw fun K hK hsub ↦
      hu.eventually (h.compact_inside h' hγ hδ hk hd hQ hm hK (hsub.trans interior_subset))
  · apply le_trans _ (show (μ : Measure ℂ) (closure (openSector δ γ)ᶜ) ≤ _ from ?_)
    · refine limsup_moving_domain hw ?_
      intro K hK hsub
      rw [compl_compl] at hsub
      filter_upwards [hu.eventually (h'.compact_inside h hδ hγ hk hd hQ hm hK
        (hsub.trans interior_subset))] with i hi z hz hn
      exact (hi hz).2.2.not_ge hn.2.2.le
    rw [(isOpen_openSector hδ hγ hk hd hQ hm).isClosed_compl.closure_eq]
    apply measure_mono_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (auxiliary_ray_null hγ hk hd hQ hm hs he),
      measure_eq_zero_iff_ae_notMem.mp (auxiliary_ray_null hδ hk hd hQ hm hs he)]
      with z hg hf hnot
    exact ⟨hg,hf,lt_of_le_of_ne (not_lt.mp (fun hl ↦ hnot ⟨hf,hg,hl⟩))
      (different_turns hγ hδ hne hk hd hQ hm hg hf).symm⟩
  · infer_param
  · infer_param

end HeunSpectralTrees.Selection
