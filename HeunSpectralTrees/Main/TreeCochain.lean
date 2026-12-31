module

public import HeunSpectralTrees.Geometry.Winding
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Integrating arbitrary real increments on the edges of a tree -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry SimpleGraph

variable {V E : Type*} {src dst : E → V}

theorem equal_on_graph {X : Type*} (h : (incidenceGraph src dst).Connected)
    {f : V → X} (hf : ∀ e, f (src e) = f (dst e)) (v w : V) : f v = f w := by
  obtain ⟨p⟩ := h v w
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    obtain ⟨⟨e,he⟩,_⟩ := (fromEdgeSet_adj _).mp hab
    have h' : f a = f b := by
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩
      · rw [← ha,← hb,hf e]
      · rw [← ha,← hb,hf e]
    exact h'.trans ih

def boundaryValue (src dst : E → V) (a : V) : (V → ℝ) →ₗ[ℝ] ((E → ℝ) × ℝ) where
  toFun f := (fun e ↦ f (dst e) - f (src e),f a)
  map_add' f g := Prod.ext (by ext; simp; abel) rfl
  map_smul' r f := Prod.ext (by ext; simp [mul_sub]) rfl

variable [Fintype V] [Fintype E]

theorem prescribe_increments (ht : (incidenceGraph src dst).IsTree)
    (hn : ∀ e, src e ≠ dst e) (hi : Function.Injective fun e ↦ s(src e,dst e))
    (a : V) (t : ℝ) (d : E → ℝ) :
    ∃ f : V → ℝ, f a = t ∧ ∀ e, f (dst e) - f (src e) = d e := by
  classical
  obtain ⟨h,hc⟩ := isTree_iff_connected_and_card.mp ht
  have heq : (incidenceGraph src dst).edgeSet = Set.range fun e => s(src e, dst e) := by
    rw [incidenceGraph, edgeSet_fromEdgeSet]
    refine Set.Subset.antisymm Set.sdiff_subset ?_
    rintro _ ⟨e, rfl⟩
    exact ⟨⟨e, rfl⟩, fun hd => hn e (Sym2.mk_isDiag_iff.mp hd)⟩
  rw [Nat.card_coe_set_eq, heq, Set.ncard_range_of_injective hi,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  have inj : Function.Injective (boundaryValue src dst a) := by
    intro f g he
    have hv (e : E) : (f-g) (src e) = (f-g) (dst e) := by
      have hh : f (dst e) - f (src e) = g (dst e) - g (src e) :=
        congrFun (congrArg Prod.fst he) e
      simp only [Pi.sub_apply]
      linarith
    funext v
    apply sub_eq_zero.mp
    exact (equal_on_graph h hv v a).trans (sub_eq_zero.mpr (congrArg Prod.snd he))
  have he : Module.finrank ℝ (V → ℝ) = Module.finrank ℝ ((E → ℝ) × ℝ) := by
    rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,Module.finrank_self]
    omega
  obtain ⟨f,hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp inj (d,t)
  exact ⟨f,congrArg Prod.snd hf,fun e ↦ congrFun (congrArg Prod.fst hf) e⟩

end HeunSpectralTrees.Planar
