module

public import HeunSpectralTrees.LowContact.StockContact

@[expose] public section

/-! # The two possible length orders on the Y-X ray -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low.Five
open scoped ComplexConjugate
variable {b : Bool} {i j l u : Pole} {q : Pole → ℂ} {s t a c x R A B : ℝ} {F : ℝ → ℂ}

variable (h : Closed b i q)
include h

set_option maxHeartbeats 500000 in
theorem stock_YX (he : h.sector.y = h.sector.x) (hd : h.sector.d < h.sector.x)
    (hn : ‖h.sector.Y‖ < ‖h.sector.X‖) :
    StockPair b i q 0 1 (-h.sector.x) 1 h.sector.factorYX := by
  have hy : Phase (site b i q 0) (-h.sector.x) := he ▸ h.sector.hy
  have hw : width b i q 0 = 0 := by
    change width b i q 2 + width b i q 1 + width b i q 0 = width b i q 2 + width b i q 1 at he
    linarith
  refine ⟨h.good,hy,h.sector.hx,forward_step (j := 0) hw,.inl rfl,hn,?_,rfl,?_⟩
  · exact congrArg Neg.neg he
  intro u hu t ht
  rcases hu with rfl|rfl
  · exact product_YX h hd hy ht
  exact product_YX h hd h.sector.hx ht

theorem stock_XY (he : h.sector.y = h.sector.x) (hd : h.sector.d < h.sector.x)
    (hn : ‖h.sector.X‖ < ‖h.sector.Y‖) :
    StockPair b i q 1 0 (-h.sector.x) (-1) h.sector.factorYX := by
  have hy : Phase (site b i q 0) (-h.sector.x) := he ▸ h.sector.hy
  have hw : width b i q 0 = 0 := by
    change width b i q 2 + width b i q 1 + width b i q 0 = width b i q 2 + width b i q 1 at he
    linarith
  refine ⟨h.good,h.sector.hx,hy,reverse_step hw,.inr rfl,hn,rfl,?_,?_⟩
  · exact congrArg Neg.neg he
  intro u hu t ht
  rw [mul_comm (stock b i q u 1 t)]
  rcases hu with rfl|rfl
  · exact product_YX h hd h.sector.hx ht
  exact product_YX h hd hy ht

set_option maxHeartbeats 500000 in
theorem stock_XB (he : h.sector.x = h.sector.d) (hy : h.sector.x < h.sector.y)
    (hn : ‖h.sector.X‖ < ‖h.sector.B‖) :
    StockPair b i q 1 2 (-h.sector.x) 1 h.sector.factorXB := by
  have hb : Phase (site b i q 2) (-h.sector.x) := he.symm ▸ h.sector.hb
  have hw : width b i q 1 = 0 := by
    change width b i q 2 + width b i q 1 = width b i q 2 at he
    linarith
  refine ⟨h.good,h.sector.hx,hb,forward_step (j := 1) hw,.inl rfl,hn,rfl,?_,?_⟩
  · exact congrArg Neg.neg he.symm
  intro u hu t ht
  rcases hu with rfl|rfl
  · exact product_XB h hy h.sector.hx ht
  exact product_XB h hy hb ht

end Broken
end HeunSpectralTrees.LowContact.Motion
