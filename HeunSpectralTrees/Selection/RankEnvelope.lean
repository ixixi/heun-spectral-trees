module

public import HeunSpectralTrees.Selection.RankAction
public import HeunSpectralTrees.Geometry.LocalEnvelope

/-!
# A single finite envelope with all first variations
-/

@[expose] public section

open Polynomial Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p : Marked k}

theorem variation_envelope (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (ht : (rootPolynomial p.1).eval p.2 ≠ 0) :
    ∃ F : {γ // RayAt p γ} → Marked k → ℂ,
      (∀ γ, AnalyticAt ℂ (F γ) p) ∧
      (∀ γ, (F γ p).re = metricHeight k (rootPolynomial p.1) p.2) ∧
      (∀ γ, ∀ v : Marked k, fderiv ℂ (F γ) p v = (k:ℂ)⁻¹ *
        (v.2 * rayMoment γ.val p.2 - ∑ j, v.1 j * rayMoment γ.val (p.1 j))) ∧
      (∀ᶠ q in 𝓝 p, IsGreatest (range fun γ ↦ (F γ q).re)
        (metricHeight k (rootPolynomial q.1) q.2)) ∧
      (∀ γ, ∀ᶠ q in 𝓝 (p,γ.val), RayAt q.1 q.2 →
        (F γ q.1).re = metricHeight k (rootPolynomial q.1.1) q.1.2) := by
  have : Finite {γ // RayAt p γ} := (shortestRay_count hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial p.1) hm ht).2.1
  obtain ⟨P,h₀,hp,h⟩ := analytic_actions hk hm ht
  have hv := eventually_all.mpr fun γ : {γ // RayAt p γ} ↦
    action_variation γ.property hk hm ht h₀ hp
  obtain ⟨s,hs,hs'⟩ := (h.and hv).exists
  choose F hF using fun γ : {γ // RayAt p γ} ↦ hs γ.val γ.property
  exact ⟨F,fun γ ↦ (hF γ).1,fun γ ↦ (hF γ).2.2.1.self_of_nhds γ.property,
    fun γ ↦ hs' γ _ (hF γ),action_envelope hk hm ht hF,fun γ ↦ (hF γ).2.2.1⟩

end HeunSpectralTrees.Selection
