module

public import HeunSpectralTrees.Geometry.LocalLabel
public import HeunSpectralTrees.Geometry.MovingCompact

/-! # No new departure labels under perturbation -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set
open scoped Topology

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {a : ℂ} {Q : Polynomial ℂ}

def sampleLabel (k : ℕ) (g : ℂ → ℂ) (τ : ℝ)
    (q : ((Fin (k+1) → ℂ) × ℂ) × (ℝ → ℂ)) : ℂ :=
  branchLabel k g (scaledPosition k q.1.2 q.2 τ)

theorem stable_labels (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial ξ).rootMultiplicity z < k)
    (hq : (rootPolynomial ξ).eval a ≠ 0) :
    ∃ (g : ℂ → ℂ) (τ : ℝ), 0 < τ ∧ ∀ᶠ p in 𝓝 (ξ,a),
      let R := IsShortestRay k (rootPolynomial p.1) p.2
      (∀ γ δ, R γ → R δ → sampleLabel k g τ (p,γ) = sampleLabel k g τ (p,δ) → γ = δ) ∧
      ∀ γ, R γ → ∃ δ, IsShortestRay k (rootPolynomial ξ) a δ ∧
        sampleLabel k g τ (p,γ) = sampleLabel k g τ ((ξ,a),δ) := by
  obtain ⟨g,τ,hτ,h⟩ := common_departure_chart hk hm hq
  let f := sampleLabel k g τ
  let S := {l | l ∈ nthRootsFinset (k+1) (1:ℂ) ∧
    ∀ γ, IsShortestRay k (rootPolynomial ξ) a γ → l ≠ f ((ξ,a),γ)}
  have hclosed : IsClosed S := ((nthRootsFinset (k+1) (1:ℂ)).finite_toSet.subset
    (show S ⊆ _ from fun _ hl => hl.1)).isClosed
  let V := interior (f ⁻¹' Sᶜ)
  have h₀ (γ : ℝ → ℂ) (hγ : IsShortestRay k (rootPolynomial ξ) a γ) :
      ((ξ,a),γ) ∈ V := by
    have hs := h.self_of_nhds.2 γ hγ τ (right_mem_Ioc.mpr hτ)
    have hc : Continuous (fun q : ((Fin (k+1) → ℂ) × ℂ) × (ℝ → ℂ) =>
        scaledPosition k q.1.2 q.2 τ) := by
      unfold scaledPosition
      fun_prop
    have hf : ContinuousAt f ((ξ,a),γ) :=
      (continuousAt_branchLabel hs).comp' (f := fun q : ((Fin (k+1) → ℂ) × ℂ) × (ℝ → ℂ) => scaledPosition k q.1.2 q.2 τ)
        hc.continuousAt
    exact mem_interior_iff_mem_nhds.mpr (hf.preimage_mem_nhds
      (hclosed.isOpen_compl.mem_nhds (show f ((ξ,a),γ) ∉ S from fun hx => hx.2 γ hγ rfl)))
  refine ⟨g,τ,hτ,?_⟩
  filter_upwards [h, eventually_labelled_rays hk hm (show IsOpen V from isOpen_interior) h₀,
    (continuous_fst.tendsto (ξ,a)).eventually (eventually_multiplicity_lt hm),
    ((continuous_eval_labels k).continuousAt (x := (ξ,a))).eventually_ne hq]
    with p hp hv hm' hq'
  refine ⟨fun γ δ hγ hδ => hγ.eq_of_branchLabel hδ hk
    (natDegree_rootPolynomial p.1) (monic_rootPolynomial p.1) hm' hq' hτ hp.1 hp.2,?_⟩
  intro γ hγ
  have hn : f (p,γ) ∉ S := interior_subset (hv γ hγ)
  by_contra! hh
  exact hn ⟨branchLabel_mem (hp.2 γ hγ τ (right_mem_Ioc.mpr hτ)),hh⟩

theorem moving_ray_embedding (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial ξ).rootMultiplicity z < k)
    (hq : (rootPolynomial ξ).eval a ≠ 0) :
    ∀ᶠ p in 𝓝 (ξ,a), Nonempty ({γ // IsShortestRay k (rootPolynomial p.1) p.2 γ} ↪
      {γ // IsShortestRay k (rootPolynomial ξ) a γ}) := by
  obtain ⟨g,τ,_,h⟩ := stable_labels hk hm hq
  filter_upwards [h] with p hp
  choose f hf he using fun γ : {γ // IsShortestRay k (rootPolynomial p.1) p.2 γ} =>
    hp.2 γ.val γ.property
  refine ⟨⟨fun γ => ⟨f γ,hf γ⟩,?_⟩⟩
  intro γ δ hfg
  have heq : f γ = f δ := congrArg Subtype.val hfg
  refine Subtype.ext (hp.1 γ.val δ.val γ.property δ.property ?_)
  rw [he γ,he δ,heq]

theorem eventually_ray_count_le (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial ξ).rootMultiplicity z < k)
    (hq : (rootPolynomial ξ).eval a ≠ 0) :
    ∀ᶠ p in 𝓝 (ξ,a),
      Nat.card {γ // IsShortestRay k (rootPolynomial p.1) p.2 γ} ≤
      Nat.card {γ // IsShortestRay k (rootPolynomial ξ) a γ} := by
  have := (shortestRay_count hk (natDegree_rootPolynomial ξ) (monic_rootPolynomial ξ)
    hm hq).2.1
  exact (moving_ray_embedding hk hm hq).mono fun _ h => Nat.card_le_card_of_injective _ h.some.injective

theorem eventually_unique (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial ξ).rootMultiplicity z < k)
    (hq : (rootPolynomial ξ).eval a ≠ 0) (hn : ¬ IsTie k (rootPolynomial ξ) a) :
    ∀ᶠ p in 𝓝 (ξ,a), ¬ IsTie k (rootPolynomial p.1) p.2 := by
  filter_upwards [moving_ray_embedding hk hm hq] with p hp
  rintro ⟨γ,δ,hγ,hδ,hne⟩
  obtain ⟨f⟩ := hp
  have he : f ⟨γ,hγ⟩ = f ⟨δ,hδ⟩ := Subtype.ext
    (by_contra fun h => hn ⟨_,_,(f ⟨γ,hγ⟩).property,(f ⟨δ,hδ⟩).property,h⟩)
  exact hne (congrArg Subtype.val (f.injective he))

theorem isClosed_spectralTree (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k) :
    IsClosed (spectralTree k Q) := by
  obtain ⟨ξ,hξ⟩ := exists_root_labels hd
  have he := rootPolynomial_of_monic hQ hξ
  subst Q
  have h₀ := (monic_rootPolynomial ξ).ne_zero
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro a ha
  have hq : (rootPolynomial ξ).eval a ≠ 0 := fun h =>
    ha (Or.inl (Multiset.mem_toFinset.mpr ((mem_roots h₀).mpr h)))
  have hn : ¬ IsTie k (rootPolynomial ξ) a := fun h => ha (Or.inr ⟨hq,h⟩)
  have ht : Tendsto (fun z => (ξ,z)) (𝓝 a) (𝓝 (ξ,a)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (eventually_unique hk hm hq hn),
    (rootPolynomial ξ).continuous.continuousAt.eventually_ne hq] with z hz hq'
  rintro (hu|hu)
  · exact hq' ((mem_roots h₀).mp (Multiset.mem_toFinset.mp hu))
  · exact hz hu.2

end HeunSpectralTrees.Geometry
