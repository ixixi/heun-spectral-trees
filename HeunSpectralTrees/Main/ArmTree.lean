module

public import HeunSpectralTrees.Main.ArmInterior

/-! # A finite embedded tree with the predicted degrees and positive edge masses -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Selection Set Filter MeasureTheory Polynomial Transfer
open scoped Topology Function
variable {k : ℕ} {Q : ℂ[X]} {μ : ProbabilityMeasure ℂ}

/-- A finite presentation by actual open subarcs of the support. The
chosen vertex set can include extra vertices of degree two. -/
structure EmbeddedTree (k : ℕ) (Q : ℂ[X]) (μ : Measure ℂ) (V : Set ℂ) : Prop where
  subdivision : Subdivision k Q μ V
  finite : Finite (edgeSet k Q μ V)
  connected : IsConnected (spectralTree k Q)
  tree : (embeddedGraph k Q μ V).IsTree
  simple : SimpleEdges k Q μ V
  roots : (Q.roots.toFinset : Set ℂ) ⊆ V
  degree : ∀ v : V, Nat.card ((embeddedGraph k Q μ V).neighborSet v) = Nat.card (LocalRay k Q v)
  leaves : ∀ v : V, Nat.card ((embeddedGraph k Q μ V).neighborSet v) = 1 → v.val ∈ Q.roots.toFinset
  ordinary : ∀ t ∈ spectralTree k Q \ V, Q.eval t ≠ 0 ∧ Nat.card (LocalRay k Q t) = 2
  positive : ∀ s : edgeSet k Q μ V, 0 < μ.real s.val
  total : ∀ [Fintype (edgeSet k Q μ V)], ∑ s : edgeSet k Q μ V, μ.real s.val = 1
  complement : IsPreconnected (spectralTree k Q)ᶜ

theorem tree_of_charts [NullSingletonClass (μ : Measure ℂ)]
    (hk : 3 ≤ k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (ht : (μ : Measure ℂ).support = spectralTree k Q)
    {c : ℝ} (he : ∀ w, logKernel μ w = metricHeight k Q w - c)
    (hf : FullOrientation k)
    (hr : ∀ ξ, Q.eval ξ = 0 →
      ∃ d r z θ, ArmChart k Q ξ d r z θ ∧ d = Nat.card (LocalRay k Q ξ)) :
    ∃ V, EmbeddedTree k Q μ V := by
  classical
  have hk' : 0 < k := by omega
  have H (t : ℂ) (h : t ∈ spectralTree k Q) :
      ∃ g : Chart k Q μ t, g.d = Nat.card (LocalRay k Q t) := by
    have ha : ∃ d r z θ, ArmChart k Q t d r z θ ∧ d = Nat.card (LocalRay k Q t) := by
      rcases h with h|⟨hq,hu⟩
      · exact hr t ((mem_roots hQ.ne_zero).mp (Multiset.mem_toFinset.mp h))
      · exact nonroot_chart hk hf hd hQ hm hq hu
    obtain ⟨d,r,z,θ,h,h'⟩ := ha
    obtain ⟨g,hg⟩ := chart_of_arm hk' hd hQ hm hs he h
    exact ⟨g,hg.trans h'⟩
  choose G hG using H
  obtain ⟨V,D⟩ := exists_subdivision G (ht ▸ hs)
  let F (v : V) := G v.val (D.subset v.property)
  obtain ⟨hc,hg,hi⟩ := D.graph F hk' hd hQ hm ht
  have hdeg (v : V) := (D.degree F hi v).trans (hG v.val _)
  have ho (s : edgeSet k Q μ V) : relWindow s.val (μ : Measure ℂ).support := by
    rw [ht]
    exact (edge s).window
  refine ⟨V,D,D.finite_edges F,hc,hg,hi,D.roots hQ,hdeg,?_,?_,?_,?_,
    D.complement F hg hi⟩
  · intro v hv
    exact one_ray_root hk' hd hQ hm (D.subset v.property) ((hdeg v).symm.trans hv)
  · intro t ht
    obtain ⟨s,h⟩ := D.covered t ht
    exact (edge s).ordinary h
  · exact fun s ↦ relative_mass_pos (edge s).nonempty (ho s)
  · intro
    have : Finite V := D.finite
    exact sum_open_arc_mass Subtype.val (fun s : edgeSet k Q μ V ↦ s.val)
      (ht.trans D.covers) ho edge_disjoint

end HeunSpectralTrees.Planar
