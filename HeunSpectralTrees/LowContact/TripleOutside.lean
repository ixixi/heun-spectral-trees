module

public import HeunSpectralTrees.LowContact.TripleBand

@[expose] public section

/-! # Common directions toward the two outer poles of a triple -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {Q : Fin (4+1) → ℂ} {i j : Fin (4+1)} {t : ℝ}

theorem triple_same (h : LowRadial.gap Q i = 0) (h' : LowRadial.gap Q (i+1) = 0)
    (ha : j ≠ i) (hb : j ≠ i+1) (hc : j ≠ i+1+1)
    (m : Fin (4+1)) (hm : m=i ∨ m=i+1 ∨ m=i+1+1) :
    LowRadial.tilt Q m j = LowRadial.tilt Q i j := by
  have he := tilt_away h ha hb
  rcases hm with rfl|rfl|rfl
  · rfl
  · exact he.symm
  exact (he.trans (tilt_away h' hb hc)).symm

theorem triple_outside (hQ : Good Q) (hg : ∀ j, LowRadial.gap Q j < π)
    (h : LowRadial.gap Q i = 0) (h' : LowRadial.gap Q (i+1) = 0) :
    ∃ l u, u-l < 1 ∧ ∀ t ∈ core, ∀ m, m=i ∨ m=i+1 ∨ m=i+1+1 →
      bankAngle Q m (i+1+1+1) t + bankAngle Q m (i+1+1+1+1) t ∈ Icc l u := by
  let j := i+1+1
  let r := i+1+1+1
  let s := i+1+1+1+1
  have hh : ∀ i : Fin (4+1), i+1+1+1 ≠ i ∧ i+1+1+1 ≠ i+1 ∧ i+1+1+1 ≠ i+1+1 ∧
      i+1+1+1+1 ≠ i ∧ i+1+1+1+1 ≠ i+1 ∧ i+1+1+1+1 ≠ i+1+1 ∧
      i+1+1+1+1+1 = i := by decide
  obtain ⟨a,b,c,d,e,f,g⟩ := hh i
  refine ⟨LowRadial.gap Q j/π-1,1-LowRadial.gap Q s/π,?_,?_⟩
  · have he := gap_sum Q
    rw [cyclic_five _ i,h,h'] at he
    have hz : 1 < LowRadial.gap Q j/π+LowRadial.gap Q s/π := by
      rw [← add_div,lt_div_iff₀ pi_pos];unfold j s;linarith [hg (i+1+1+1)]
    linarith
  intro t ht m hm
  have h₁ := tilt_next_gap (by decide : 0<4) Q j
  have h₂ := tilt_next_gap (by decide : 0<4) Q s
  rw [show s+1=i from g] at h₂
  have h₃ := (tilt_opposite Q d.symm).trans (congrArg Neg.neg h₂)
  have h₄ : LowRadial.tilt Q m r = LowRadial.tilt Q j r :=
    (triple_same h h' a b c m hm).trans (triple_same h h' a b c j (.inr (.inr rfl))).symm
  obtain ⟨h₅,h₆⟩ := edge_limits hQ ht (hg j) (h₄.trans h₁)
  obtain ⟨h₇,h₈⟩ := reverse_limits hQ ht (hg s) ((triple_same h h' d e f m hm).trans h₃)
  change bankAngle Q m r t + bankAngle Q m s t ∈ Icc _ _
  constructor <;> linarith

end Broken
end HeunSpectralTrees.LowContact.Motion
