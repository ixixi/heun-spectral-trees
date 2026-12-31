module

public import HeunSpectralTrees.Selection.CountsMoving

/-!
# Winding membership and zero counts in moving sectors
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open MeasureTheory HeunSpectralTrees.Periods
open scoped Real Classical

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {μ : ProbabilityMeasure ℂ}

variable {E : Type*} [TopologicalSpace E] {p : E} {A B : E → ℝ → ℂ} {a b : E → ℂ}

theorem RayMotion.compact_agree (h : RayMotion A p γ a) (h' : RayMotion B p δ b)
    (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ) (hne : γ ≠ δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    {K : Set ℂ} (hK : IsCompact K) (hsub : Disjoint K (range γ ∪ range δ)) :
    ∀ᶠ q in 𝓝 p, ∀ w ∈ K, w ∈ openSector (A q) (B q) ↔ w ∈ openSector γ δ := by
  apply hK.eventually_forall_of_forall_eventually
  intro w hw
  have hg : w ∉ range γ := fun h₁ ↦ Set.disjoint_left.mp hsub hw (.inl h₁)
  have hf : w ∉ range δ := fun h₁ ↦ Set.disjoint_left.mp hsub hw (.inr h₁)
  obtain ⟨h₁,h₂⟩ := h.turn hγ hk hd hQ hm hg
  obtain ⟨h₃,h₄⟩ := h'.turn hδ hk hd hQ hm hf
  have hs := (continuous_snd.tendsto (p,w)).eventually
    (openSector_near hγ hδ hk hd hQ hm hg hf)
  rcases (different_turns hγ hδ hne hk hd hQ hm hg hf).lt_or_gt with hlt|hlt
  · filter_upwards [h₂.eventually_lt h₄ hlt,hs] with u hu hv
    exact iff_of_false (fun hx ↦ hu.not_ge hx.2.2.le)
      (fun hx ↦ hlt.not_ge (hv.mp hx).2.2.le)
  filter_upwards [h₁,h₃,h₄.eventually_lt h₂ hlt,hs] with u hu hv he hx
  exact iff_of_true ⟨hu,hv,he⟩ (hx.mpr ⟨hg,hf,hlt⟩)

theorem RayMotion.count_limit (h : RayMotion A p γ a) (h' : RayMotion B p δ b)
    (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ) (hne : γ ≠ δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z)
    {S : ℕ → ℂ[X]} (hd' : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    {l : ℕ} (hw : Tendsto (fun i ↦ zeroMeasure (jet (S i) l)) atTop (𝓝 μ))
    {u : ℕ → E} (hu : Tendsto u atTop (𝓝 p)) :
    Tendsto (fun i ↦ ((jet (S i) l).roots.countP
      (· ∈ openSector (A (u i)) (B (u i))) : ℝ) / (((S i).natDegree - l : ℕ) : ℝ))
      atTop (𝓝 (sectorFraction γ δ μ)) := by
  have ht := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ℂ) (openSector γ δ))).comp
    (h.measure_limit h' hγ hδ hne hk hd hQ hm hs he hw hu)
  apply ht.congr'
  filter_upwards [hd'.eventually (eventually_gt_atTop l)] with i hi
  exact zeroMeasure_jet_count hi _

end HeunSpectralTrees.Selection
