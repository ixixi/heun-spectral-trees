module

public import HeunSpectralTrees.LowContact.TieInterval

@[expose] public section

/-! # The four labelled factors at a first tie in order three -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {Q : Fin (3+1) → ℂ} {i : Fin (3+1)} {t : ℝ}

theorem cyclic_four (f : Fin (3+1) → ℝ) (i : Fin (3+1)) :
    ∑ j, f j = f i + f (i+1) + f (i+1+1) + f (i+1+1+1) := by
  rw [← Equiv.sum_comp (Equiv.addLeft i) f]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    Equiv.coe_addLeft,add_zero]
  simp only [add_assoc]
  rfl

theorem outer_tilts (h : LowRadial.gap Q i = 0) :
    let j := i+1
    let r := j+1
    let s := r+1
    LowRadial.tilt Q j r = (π-LowRadial.gap Q j)/2 ∧
    LowRadial.tilt Q i r = (π-LowRadial.gap Q j)/2 ∧
    LowRadial.tilt Q i s = -((π-LowRadial.gap Q s)/2) ∧
    LowRadial.tilt Q j s = -((π-LowRadial.gap Q s)/2) := by
  have hh : ∀ a : Fin (3+1), a+1+1 ≠ a ∧ a+1+1 ≠ a+1 ∧
      a+1+1+1 ≠ a ∧ a+1+1+1 ≠ a+1 ∧ a+1+1+1+1 = a := by decide
  obtain ⟨a,b,c,d,e⟩ := hh i
  have h₁ := tilt_next_gap (by decide : 0<3) Q (i+1)
  have h₂ := tilt_next_gap (by decide : 0<3) Q (i+1+1+1)
  rw [e] at h₂
  have h₃ := (tilt_opposite Q c.symm).trans (congrArg Neg.neg h₂)
  exact ⟨h₁,(tilt_away h a b).trans h₁,h₃,(tilt_away h c d).symm.trans h₃⟩

theorem third_interval (hQ : Good Q) (hg : ∀ l, LowRadial.gap Q l < π)
    (h : LowRadial.gap Q i = 0) :
    ∃ l u : ℝ, u-l < 2 ∧ ∀ t ∈ core,
      totalAngle Q i t ∈ Icc l u ∧ totalAngle Q (i+1) t ∈ Icc l u := by
  let j := i+1
  let s := i+1+1+1
  obtain ⟨l,hl⟩ := tied_step (by decide) hQ h
  refine ⟨l+(LowRadial.gap Q j/π-1),l+1+(1-LowRadial.gap Q s/π),?_,?_⟩
  · have he := gap_sum Q
    rw [cyclic_four _ i,h] at he
    have hz : 1 < LowRadial.gap Q j/π+LowRadial.gap Q s/π := by
      rw [← add_div,lt_div_iff₀ pi_pos];unfold j s;linarith [hg (i+1+1)]
    linarith
  intro t ht
  obtain ⟨hj,hi,hi',hj'⟩ := outer_tilts h
  obtain ⟨a,b⟩ := hl t ht
  obtain ⟨c,d⟩ := edge_limits hQ ht (hg j) hi
  obtain ⟨e,f⟩ := edge_limits hQ ht (hg j) hj
  obtain ⟨g,m⟩ := reverse_limits hQ ht (hg s) hi'
  obtain ⟨n,p⟩ := reverse_limits hQ ht (hg s) hj'
  rw [totalAngle,totalAngle,cyclic_four _ i,cyclic_four _ i,bank_self hQ i ht,bank_self hQ (i+1) ht]
  simp only [j,s,mem_Icc] at *
  constructor <;> constructor <;> linarith

end Broken
end HeunSpectralTrees.LowContact.Motion
