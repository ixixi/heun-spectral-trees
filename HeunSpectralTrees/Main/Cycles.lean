module

public import HeunSpectralTrees.Main.ArmTree

@[expose] public section

/-! # The real cycle space and the numbers of vertices and edges -/

noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry SimpleGraph Set MeasureTheory Polynomial

/-- The real edge chains whose boundary vanishes against every vertex function. -/
def cycleSpace {V E : Type*} [Fintype E] (src dst : E → V) : Submodule ℝ (E → ℝ) where
  carrier := {c | ∀ f : V → ℝ, ∑ e, c e * (f (dst e) - f (src e)) = 0}
  zero_mem' := by intro f; simp
  add_mem' := by
    intro c d hc hd f
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,hc f,hd f,zero_add]
  smul_mem' := by
    intro a c hc f
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,hc f,mul_zero]

theorem cycleSpace_zero {V E : Type*} [Fintype V] [Fintype E] {src dst : E → V}
    (ht : (incidenceGraph src dst).IsTree)
    (hn : ∀ e, src e ≠ dst e) (hi : Function.Injective fun e ↦ s(src e,dst e)) :
    cycleSpace src dst = ⊥ := by
  classical
  apply eq_bot_iff.mpr
  intro c hc
  change c = 0
  funext e
  change c e = 0
  obtain ⟨f,_,hf⟩ := prescribe_increments ht hn hi (src e) 0 (fun d => if d = e then 1 else 0)
  have h : ∑ d, c d * (f (dst d) - f (src d)) = 0 := hc f
  simpa only [hf,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h

variable {k : ℕ} {Q : ℂ[X]} {V : Set ℂ} {μ : Measure ℂ}

theorem EmbeddedTree.count (h : EmbeddedTree k Q μ V) :
    Nat.card V = Nat.card (edgeSet k Q μ V) + 1 ∧
    ∀ [Fintype (edgeSet k Q μ V)],
      Module.finrank ℝ (cycleSpace (E := edgeSet k Q μ V) edgeStart edgeStop) = 0 := by
  classical
  let E := edgeSet k Q μ V
  let := h.subdivision.finite.fintype
  have : Finite E := h.finite
  have heq : (embeddedGraph k Q μ V).edgeSet =
      Set.range (fun e : E => s(edgeStart e,edgeStop e)) := by
    rw [embeddedGraph,incidenceGraph,edgeSet_fromEdgeSet]
    refine Set.Subset.antisymm Set.sdiff_subset ?_
    rintro _ ⟨e, rfl⟩
    exact ⟨⟨e,rfl⟩,fun hd => edge_ends_ne e (Sym2.mk_isDiag_iff.mp hd)⟩
  constructor
  · have hc := (isTree_iff_connected_and_card.mp h.tree).2
    rw [Nat.card_coe_set_eq,heq,Set.ncard_range_of_injective h.simple] at hc
    omega
  · intro inst
    rw [@cycleSpace_zero _ _ _ inst _ _ h.tree edge_ends_ne h.simple]
    simp

end HeunSpectralTrees.Planar
