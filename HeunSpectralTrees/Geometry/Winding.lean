module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

open Finset SimpleGraph

/-! # The winding count for finite networks of arcs

Each open arc has a separate index in `E`. Both ends are counted even when they have
the same vertex. We prove from the winding and mass identities that the endpoint map
is loopless and injective on unordered pairs. No connectedness assumption is needed.
-/

namespace HeunSpectralTrees.Geometry

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (src dst : E → V) (b c mass : E → ℝ)

/-- Sum of outgoing terminal angle gaps in turns, with incidences repeated. -/
noncomputable def winding (v : V) : ℝ :=
  ∑ e, ((if v = src e then b e else 0) + (if v = dst e then c e else 0))

omit [Fintype V] in
/-- Incidence count over any choice of vertices. -/
theorem sum_winding (S : Finset V) :
    ∑ v ∈ S, winding src dst b c v =
      ∑ e, ((if src e ∈ S then b e else 0) + (if dst e ∈ S then c e else 0)) := by
  unfold winding
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']

/-- Edges for which both ends belong to a vertex set. -/
def internalEdges (S : Finset V) : Finset E :=
  univ.filter fun e => src e ∈ S ∧ dst e ∈ S

omit [Fintype V] in
/-- Each internal arc uses more than one turn of the available angle budget. -/
theorem card_internalEdges_lt
    (hb : ∀ e, 0 ≤ b e) (hc : ∀ e, 0 ≤ c e)
    (hedge : ∀ e, 1 < b e + c e) (hq : ∀ v, winding src dst b c v = 1)
    {S : Finset V} (hS : S.Nonempty) :
    (internalEdges src dst S).card < S.card := by
  have hv : ∑ e, ((if src e ∈ S then b e else 0) + (if dst e ∈ S then c e else 0)) =
      (S.card : ℝ) := by
    rw [← sum_winding]
    simp [hq]
  by_cases hI : (internalEdges src dst S).Nonempty
  · have hlt : ((internalEdges src dst S).card : ℝ) < (S.card : ℝ) := by
      calc
        _ = ∑ _e ∈ internalEdges src dst S, (1 : ℝ) := by simp
        _ < ∑ e ∈ internalEdges src dst S, (b e + c e) :=
          sum_lt_sum_of_nonempty hI (fun e _ => hedge e)
        _ ≤ _ := by
          rw [← hv, internalEdges, sum_filter]
          refine sum_le_sum fun e _ => ?_
          by_cases hs : src e ∈ S <;> by_cases hd : dst e ∈ S <;>
            simp [hs, hd, hb, hc]
    exact_mod_cast hlt
  · rw [not_nonempty_iff_eq_empty.mp hI, card_empty]
    exact card_pos.mpr hS

/-- Equation (6.2) counts the original arcs with their multiplicity. -/
theorem winding_card
    (hedge : ∀ e, b e + c e = 1 + mass e)
    (hq : ∀ v, winding src dst b c v = 1)
    (ht : ∑ e, mass e = 1) :
    Fintype.card V = Fintype.card E + 1 := by
  have h := sum_winding src dst b c univ
  simp only [hq, mem_univ, ite_true, hedge, sum_add_distrib, ht,
    sum_const, nsmul_eq_mul, mul_one, card_univ] at h
  exact_mod_cast h

/-- The ordinary graph associated to the incidences. The main theorem shows no
information is lost in passing to this graph. -/
def incidenceGraph : SimpleGraph V := fromEdgeSet (Set.range fun e => s(src e, dst e))


omit [Fintype V] in
/-- A one-vertex subset detects a loop, including an unmarked circular component
subdivided once. -/
theorem no_loop_of_internalEdges
    (h : ∀ S : Finset V, S.Nonempty → (internalEdges src dst S).card < S.card) :
    ∀ e, src e ≠ dst e := by
  intro e he
  have hl := h {src e} (singleton_nonempty _)
  have hm : e ∈ internalEdges src dst {src e} := by simp [internalEdges, he]
  have hp := card_pos.mpr (show (internalEdges src dst {src e}).Nonempty from ⟨e, hm⟩)
  rw [card_singleton] at hl
  omega

omit [Fintype V] in
/-- A two-vertex subset detects parallel arcs in either orientation. -/
theorem injective_of_internalEdges
    (h : ∀ S : Finset V, S.Nonempty → (internalEdges src dst S).card < S.card) :
    Function.Injective fun e => s(src e, dst e) := by
  classical
  intro e f hef
  by_contra hne
  have hsub : ({e, f} : Finset E) ⊆ internalEdges src dst {src f, dst f} := by
    intro i hi
    have heq : src e = src f ∧ dst e = dst f ∨ src e = dst f ∧ dst e = src f :=
      Sym2.eq_iff.mp hef
    rcases mem_insert.mp hi with rfl | hi
    · rcases heq with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [internalEdges, a, b]
    · simp [internalEdges, mem_singleton.mp hi]
  have hl := (card_le_card hsub).trans_lt (h _ (insert_nonempty _ _))
  rw [card_pair_eq_two_iff.mpr hne,
    card_pair_eq_two_iff.mpr (no_loop_of_internalEdges src dst h f)] at hl
  omega

/-- A partition with no crossing edge contradicts the strict inequalities
for the two vertex sets. -/
theorem connected_of_internalEdges
    (h : ∀ S : Finset V, S.Nonempty → (internalEdges src dst S).card < S.card)
    (ht : Fintype.card V = Fintype.card E + 1) :
    (incidenceGraph src dst).Connected := by
  classical
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨v, fun w => ?_⟩
  by_contra hn
  let S := univ.filter fun u => (incidenceGraph src dst).Reachable v u
  have hs (u : V) : u ∈ S ↔ (incidenceGraph src dst).Reachable v u := by simp [S]
  have h₁ := h S ⟨v, (hs v).mpr Reachable.rfl⟩
  have h₂ := h Sᶜ ⟨w, mem_compl.mpr (mt (hs w).mp hn)⟩
  have hsides (e : E) : src e ∈ S ↔ dst e ∈ S := by
    have hadj : (incidenceGraph src dst).Adj (src e) (dst e) :=
      (fromEdgeSet_adj _).mpr ⟨⟨e, rfl⟩, no_loop_of_internalEdges src dst h e⟩
    rw [hs, hs]
    exact ⟨fun a => a.trans hadj.reachable, fun a => a.trans hadj.reachable.symm⟩
  have hcomp : internalEdges src dst Sᶜ = (internalEdges src dst S)ᶜ := by
    ext e
    simp [internalEdges, hsides e]
  rw [hcomp] at h₂
  have hv := card_add_card_compl S
  have he := card_add_card_compl (internalEdges src dst S)
  omega

/-- A finite network with one turn at every vertex, strictly positive mass
on every open edge, and total edge mass one is a tree. The last two conclusions
ensure that this records *all* original edges and their multiplicities. -/
theorem tree_of_winding
    (hb : ∀ e, 0 ≤ b e) (hc : ∀ e, 0 ≤ c e)
    (hp : ∀ e, 0 < mass e) (ht : ∑ e, mass e = 1)
    (hedge : ∀ e, b e + c e = 1 + mass e)
    (hq : ∀ v, winding src dst b c v = 1) :
    (incidenceGraph src dst).IsTree ∧
      (∀ e, src e ≠ dst e) ∧ Function.Injective fun e => s(src e, dst e) := by
  have h : ∀ S : Finset V, S.Nonempty → (internalEdges src dst S).card < S.card :=
    fun _ hS => card_internalEdges_lt src dst b c hb hc
      (fun e => by rw [hedge e]; exact lt_add_of_pos_right _ (hp e)) hq hS
  have hcard := winding_card src dst b c mass hedge hq ht
  have hn := no_loop_of_internalEdges src dst h
  have hi := injective_of_internalEdges src dst h
  refine ⟨isTree_iff_connected_and_card.mpr
    ⟨connected_of_internalEdges src dst h hcard, ?_⟩, hn, hi⟩
  have heq : (incidenceGraph src dst).edgeSet = Set.range fun e => s(src e, dst e) := by
    rw [incidenceGraph, edgeSet_fromEdgeSet]
    refine Set.Subset.antisymm Set.sdiff_subset ?_
    rintro _ ⟨e, rfl⟩
    exact ⟨⟨e, rfl⟩, fun hd => hn e (Sym2.mk_isDiag_iff.mp hd)⟩
  rw [Nat.card_coe_set_eq, heq, Set.ncard_range_of_injective hi,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard]

end HeunSpectralTrees.Geometry

