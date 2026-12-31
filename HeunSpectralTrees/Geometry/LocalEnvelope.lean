module

public import HeunSpectralTrees.Geometry.LocalAction
public import HeunSpectralTrees.Geometry.MovingCompact

/-! # The local maximum over analytically continued rays -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {p : Marked k} {P : Marked k × ℂ → ℂ} {s : ℝ}

theorem action_envelope (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hq : (rootPolynomial p.1).eval p.2 ≠ 0)
    {F : {γ // RayAt p γ} → Marked k → ℂ}
    (hF : ∀ γ, ActionAt p γ.val P s (F γ)) :
    ∀ᶠ q in 𝓝 p, IsGreatest (Set.range fun γ => (F γ q).re)
      (metricHeight k (rootPolynomial q.1) q.2) := by
  let V := fun γ : {γ // RayAt p γ} => {q : Marked k × (ℝ → ℂ) | RayAt q.1 q.2 →
    (F γ q.1).re = metricHeight k (rootPolynomial q.1.1) q.1.2}
  have hv := eventually_labelled_rays (ξ := p.1) (a := p.2) hk hm
    (V := ⋃ γ, interior (V γ)) (isOpen_iUnion fun _ => isOpen_interior)
    (fun γ hγ => mem_iUnion.mpr ⟨⟨γ,hγ⟩,mem_interior_iff_mem_nhds.mpr
      (hF ⟨γ,hγ⟩).2.2.1⟩)
  have : Finite {γ // RayAt p γ} := (shortestRay_count hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial p.1) hm hq).2.1
  have hu : ∀ᶠ q in 𝓝 p, ∀ γ, (F γ q).re ≤ metricHeight k (rootPolynomial q.1) q.2 :=
    eventually_all.mpr fun γ => (hF γ).2.1
  filter_upwards [hu,hv,(continuous_fst.tendsto p).eventually (eventually_multiplicity_lt hm)]
    with q hu' hv' hm'
  obtain ⟨δ,hδ,_⟩ := exists_shortestRay hk (natDegree_rootPolynomial q.1)
    (monic_rootPolynomial q.1) hm' q.2
  obtain ⟨γ,hγ⟩ := mem_iUnion.mp (hv' δ hδ)
  refine ⟨⟨γ,interior_subset hγ hδ⟩,?_⟩
  rintro _ ⟨η,rfl⟩
  exact hu' η

theorem labelled_envelope (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hq : (rootPolynomial p.1).eval p.2 ≠ 0) :
    ∃ F : {γ // IsShortestRay k (rootPolynomial p.1) p.2 γ} → Marked k → ℂ,
      (∀ γ, ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ (F γ) q) ∧
      ∀ᶠ q in 𝓝 p, IsGreatest (Set.range fun γ => (F γ q).re)
        (metricHeight k (rootPolynomial q.1) q.2) := by
  obtain ⟨P,_,_,h⟩ := analytic_actions hk hm hq
  obtain ⟨s,hs⟩ := h.exists
  choose F hF using fun γ : {γ // RayAt p γ} => hs γ.val γ.property
  exact ⟨F,fun γ => (hF γ).1.eventually_analyticAt.mono (fun _ h => h.differentiableAt),
    action_envelope hk hm hq hF⟩

end HeunSpectralTrees.Geometry
