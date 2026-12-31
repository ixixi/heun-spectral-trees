module

public import HeunSpectralTrees.Geometry.LocalEnvelope

/-! # Maximizing branches and minimizing rays are in bijection -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {p : Marked k} {P : Marked k × ℂ → ℂ} {s : ℝ}
    {F g : {γ // RayAt p γ} → Marked k → ℂ}

theorem selected_correspondence (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hq : (rootPolynomial p.1).eval p.2 ≠ 0) (hs : 0 < s)
    (h : ∀ i, SelectedAction p i.val P s (F i) (g i)) :
    ∀ᶠ q in 𝓝 p, Function.Injective (fun i => g i q) ∧
      (∀ δ, RayAt q δ → ∃! i, δ s = g i q) ∧
      ∀ i, (F i q).re = metricHeight k (rootPolynomial q.1) q.2 ↔
        ∃! δ, RayAt q δ ∧ δ s = g i q := by
  let I := {γ // RayAt p γ}
  have : Finite I := (shortestRay_count hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial p.1) hm hq).2.1
  have hinj : ∀ᶠ q in 𝓝 p, Function.Injective (fun i => g i q) := by
    unfold Function.Injective
    simp only [eventually_all]
    intro i j
    by_cases he : i = j
    · exact Eventually.of_forall (fun _ _ => he)
    have hne : g i p ≠ g j p := by
      rw [(h i).2.2.1,(h j).2.2.1]
      exact fun hh => he (Subtype.ext (i.property.eq_of_meeting j.property hk
        (natDegree_rootPolynomial p.1) hm hs hs hh))
    have hh := ((h i).2.1.continuousAt.sub (h j).2.1.continuousAt).eventually_ne
      (sub_ne_zero.mpr hne)
    exact hh.mono (fun q hq hd => False.elim (hq (sub_eq_zero.mpr hd)))
  let V := fun i : I => {q : Marked k × (ℝ → ℂ) | RayAt q.1 q.2 → q.2 s = g i q.1}
  have hv := eventually_labelled_rays (ξ := p.1) (a := p.2) hk hm
    (V := ⋃ i, interior (V i)) (isOpen_iUnion fun _ => isOpen_interior)
    (fun γ hγ => mem_iUnion.mpr ⟨⟨γ,hγ⟩,mem_interior_iff_mem_nhds.mpr
      (h ⟨γ,hγ⟩).2.2.2.2.1⟩)
  filter_upwards [hinj,hv,(continuous_fst.tendsto p).eventually (eventually_multiplicity_lt hm),
    eventually_all.mpr (fun i => (h i).2.2.2.2.2.1)] with q hi hv' hm' he
  refine ⟨hi,?_,?_⟩
  · intro δ hδ
    obtain ⟨i,h₁⟩ := mem_iUnion.mp (hv' δ hδ)
    have h₂ : δ s = g i q := interior_subset h₁ hδ
    exact ⟨i,h₂,fun j hj => hi (hj.symm.trans h₂)⟩
  · intro i
    rw [he i]
    refine ⟨?_,ExistsUnique.exists⟩
    rintro ⟨δ,hδ,hd⟩
    exact ⟨δ,⟨hδ,hd⟩,fun η hη => hη.1.eq_of_meeting hδ hk
      (natDegree_rootPolynomial q.1) hm' hs hs (hη.2.trans hd.symm)⟩

theorem selected_tie (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hq : (rootPolynomial p.1).eval p.2 ≠ 0) (hs : 0 < s)
    (h : ∀ i, SelectedAction p i.val P s (F i) (g i)) :
    ∀ᶠ q in 𝓝 p, IsTie k (rootPolynomial q.1) q.2 ↔
      ∃ i j, i ≠ j ∧ (F i q).re = metricHeight k (rootPolynomial q.1) q.2 ∧
        (F j q).re = metricHeight k (rootPolynomial q.1) q.2 := by
  have : Finite {γ // RayAt p γ} := (shortestRay_count hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial p.1) hm hq).2.1
  filter_upwards [selected_correspondence hk hm hq hs h,
    eventually_all.mpr (fun l => (h l).2.2.2.2.2.1)] with q hq' he₀
  obtain ⟨hi,hu,he⟩ := hq'
  constructor
  · rintro ⟨δ,η,hδ,hη,hne⟩
    obtain ⟨i,h₁,_⟩ := hu δ hδ
    obtain ⟨j,h₂,_⟩ := hu η hη
    have h₃ := (he₀ i).mpr ⟨δ,hδ,h₁⟩
    have h₄ := (he₀ j).mpr ⟨η,hη,h₂⟩
    refine ⟨i,j,?_,h₃,h₄⟩
    rintro rfl
    exact hne (((he i).mp h₃).unique ⟨hδ,h₁⟩ ⟨hη,h₂⟩)
  · rintro ⟨i,j,hij,h₁,h₂⟩
    obtain ⟨δ,⟨hδ,hd⟩,_⟩ := (he i).mp h₁
    obtain ⟨η,⟨hη,hh⟩,_⟩ := (he j).mp h₂
    refine ⟨δ,η,hδ,hη,?_⟩
    rintro rfl
    exact hij (hi (hd.symm.trans hh))

end HeunSpectralTrees.Geometry
