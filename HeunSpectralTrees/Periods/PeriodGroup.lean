module

public import HeunSpectralTrees.Periods.PeriodTransition
import Mathlib.Basic.Countable.Basic
import Mathlib.Tactic.Abel

/-! # Integer combinations of the countably many transition functions -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Set TopologicalSpace
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]}

theorem countable_generators {α : Type*} [Countable α] (f : α → ℂ → ℂ) :
    ∃ A : AddSubgroup (ℂ → ℂ), (A : Set (ℂ → ℂ)).Countable ∧ ∀ a, f a ∈ A := by
  let g := fun u : List α => (u.map f).sum
  let S := range (fun p : List α × List α => g p.1 - g p.2)
  let A : AddSubgroup (ℂ → ℂ) := {
    carrier := S
    add_mem' := by
      rintro _ _ ⟨⟨a,b⟩,rfl⟩ ⟨⟨c,d⟩,rfl⟩
      exact ⟨(a++c,b++d),by simp [g]; abel⟩
    zero_mem' := ⟨([],[]),by simp⟩
    neg_mem' := by
      rintro _ ⟨⟨a,b⟩,rfl⟩
      exact ⟨(b,a),by simp⟩ }
  exact ⟨A,countable_range _,fun a => ⟨([a],[]),by simp [g]⟩⟩

def representedAt (A : AddSubgroup (ℂ → ℂ)) (t : ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ g ∈ A, f =ᶠ[𝓝 t] g

variable {A : AddSubgroup (ℂ → ℂ)} {t : ℂ} {f g : ℂ → ℂ}

theorem representedAt.congr (hf : representedAt A t f) (h : f =ᶠ[𝓝 t] g) :
    representedAt A t g := by
  obtain ⟨a,ha,hf⟩ := hf
  exact ⟨a,ha,h.symm.trans hf⟩

theorem representedAt.zero (A : AddSubgroup (ℂ → ℂ)) (t : ℂ) :
    representedAt A t 0 := ⟨0,A.zero_mem,EventuallyEq.rfl⟩

theorem representedAt.neg (hf : representedAt A t f) : representedAt A t (-f) := by
  obtain ⟨a,ha,hf⟩ := hf
  exact ⟨-a,A.neg_mem ha,hf.neg⟩

theorem representedAt.add (hf : representedAt A t f) (hg : representedAt A t g) :
    representedAt A t (f+g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  exact ⟨a+b,A.add_mem ha hb,hf.add hg⟩

theorem period_catalogue (hk : 0 < k) (Q : ℂ[X]) :
    ∃ (A : AddSubgroup (ℂ → ℂ)) (B : Set (ℂ → ℂ → ℂ)),
      (A : Set (ℂ → ℂ)).Countable ∧
      (∀ a ∈ regularTriples k Q, ∃ P ∈ B, localPeriodPrimitive k Q P a) ∧
      ∀ t z y, (t,z,y) ∈ regularTriples k Q →
        ∀ P ∈ B, ∀ H ∈ B, localPeriodPrimitive k Q P (t,z,y) →
          localPeriodPrimitive k Q H (t,z,y) →
          representedAt A t (fun s => P s z - H s z) := by
  obtain ⟨B,hB,hb⟩ := period_atlas hk Q
  let : Countable B := hB.to_subtype
  obtain ⟨A,hA,ha⟩ := countable_generators (fun p : B × B × ℕ => fun s =>
    p.1.val s (denseSeq ℂ p.2.2) - p.2.1.val s (denseSeq ℂ p.2.2))
  refine ⟨A,B,hA,hb,?_⟩
  intro t z y h P hp H hh hl hr
  obtain ⟨n,hn⟩ := primitive_transition hk h hl hr
  exact ⟨_,ha (⟨P,hp⟩,⟨H,hh⟩,n),hn⟩

end HeunSpectralTrees.Periods
