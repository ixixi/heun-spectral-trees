module

public import HeunSpectralTrees.Main.ArmTurns
public import HeunSpectralTrees.Main.TreeComplement

/-! # Counting the global incidence graph by the actual angular flux -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Set Filter MeasureTheory Polynomial SimpleGraph
open scoped Topology Function
variable {k : ℕ} {Q : ℂ[X]} {μ : Measure ℂ} {V : Set ℂ}

def embeddedGraph (k : ℕ) (Q : ℂ[X]) (μ : Measure ℂ) (V : Set ℂ) :
    SimpleGraph V :=
  incidenceGraph (E := edgeSet k Q μ V) edgeStart edgeStop

def SimpleEdges (k : ℕ) (Q : ℂ[X]) (μ : Measure ℂ) (V : Set ℂ) : Prop :=
  Function.Injective fun e : edgeSet k Q μ V ↦ s(edgeStart e,edgeStop e)

theorem Subdivision.graph [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (D : Subdivision k Q μ V) (G : ∀ v : V, Chart k Q μ v.val)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : μ.support = spectralTree k Q) :
    IsConnected (spectralTree k Q) ∧ (embeddedGraph k Q μ V).IsTree ∧
      SimpleEdges k Q μ V := by
  classical
  let E := edgeSet k Q μ V
  let := D.finite.fintype
  have : Finite E := D.finite_edges G
  let := Fintype.ofFinite E
  have hcov := ht.trans D.covers
  have ho (s : E) : relWindow s.val μ.support := by
    rw [ht]
    exact (edge s).window
  let b (s : E) := (edge s).left
  let c (s : E) := (edge s).right
  have hw (v : V) : winding edgeStart edgeStop b c v = 1 :=
    winding_of_order edgeStart edgeStop b c (fun v ↦ (G v).d)
      (fun v ↦ (G v).star.degree_pos) (D.order G)
      (fun s ↦ (tracks G (Sum.inl s)).1.symm)
      (fun s ↦ (tracks G (Sum.inr s)).1.symm) (fun v ↦ (G v).θ)
      (fun s ↦ (tracks G (Sum.inl s)).weight hk hd hQ hm ht)
      (fun s ↦ (tracks G (Sum.inr s)).weight hk hd hQ hm ht) v
  obtain ⟨hT,hg,_,hi⟩ := support_tree_of_winding μ edgeStart edgeStop Subtype.val
    (fun s : E ↦ s.val) hcov ho edge_disjoint
    (fun s ↦ (edge s).connected)
    (fun s ↦ (edge_endpoint s _).mpr (Or.inl rfl))
    (fun s ↦ (edge_endpoint s _).mpr (Or.inr rfl)) b c
    (fun s ↦ (Flag.weight_pos hk hd hQ hm (μ := μ) (V := V) (Sum.inl s)).le)
    (fun s ↦ (Flag.weight_pos hk hd hQ hm (μ := μ) (V := V) (Sum.inr s)).le)
    (fun s ↦ (edge s).mass_balance) hw
  exact ⟨ht ▸ hT,hg,hi⟩

theorem Subdivision.complement
    (D : Subdivision k Q μ V) (G : ∀ v : V, Chart k Q μ v.val)
    (hg : (embeddedGraph k Q μ V).IsTree) (hi : SimpleEdges k Q μ V) :
    IsPreconnected (spectralTree k Q)ᶜ := by
  classical
  let E := edgeSet k Q μ V
  let := D.finite.fintype
  have : Finite E := D.finite_edges G
  let := Fintype.ofFinite E
  refine tree_complement (src := edgeStart) (dst := edgeStop) (p := Subtype.val)
    (γ := fun s : E ↦ (edge s).path.z) hg edge_ends_ne hi Subtype.val_injective
    (fun s ↦ (edge s).path.cont) (fun s ↦ (edge s).path.first)
    (fun s ↦ (edge s).path.last) ?_ ?_
    (fun s ↦ (edge s).path.inj.mono Ioo_subset_Icc_self) ?_
  · intro s
    rw [(edge s).path.arc,Subtype.range_coe]
    exact (edge s).avoid
  · intro s t h
    change Disjoint ((edge s).path.z '' Ioo 0 1) ((edge t).path.z '' Ioo 0 1)
    rw [(edge s).path.arc,(edge t).path.arc]
    exact edge_disjoint h
  · simpa only [Arc.arc] using D.covers

end HeunSpectralTrees.Planar
