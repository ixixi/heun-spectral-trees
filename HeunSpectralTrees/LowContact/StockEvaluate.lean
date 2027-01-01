module

public import HeunSpectralTrees.LowContact.StockPairYX

@[expose] public section

/-! # Identification of the exceptional moments in the persistence test -/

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

theorem exceptional_XB (hy : h.sector.d < h.sector.y) (he : h.sector.x = h.sector.d)
    (hn : ‖h.sector.X‖ < ‖h.sector.B‖) :
    value b i q 1 = h.sector.wx*h.sector.smallX ∧
      value b i q 2 = h.sector.wx*h.sector.largeB := by
  have p := stock_XB h he (he.trans_lt hy) hn
  have hw : turn (5* -h.sector.x/4) = h.sector.wx := by rw [Sector.wx];congr 1;ring
  rw [p.first_value,p.last_value,hw]
  exact ⟨rfl,rfl⟩

theorem exceptional_YX (hy : h.sector.d < h.sector.y) (he : h.sector.y = h.sector.x)
    {C : ℂ} {m n : ℝ} (hY : value b i q 0 = -(C*n)) (hX : value b i q 1 = -Complex.I*C*m) :
    h.sector.alignmentYX C m n := by
  have hd := hy.trans_eq he
  have hw : turn (5* -h.sector.x/4) = h.sector.wx := by rw [Sector.wx];congr 1;ring
  unfold Sector.alignmentYX
  split
  · rename_i hn
    have p := stock_YX h he hd hn
    rw [p.first_value,hw] at hY
    rw [p.last_value,hw] at hX
    exact ⟨hY,hX⟩
  rename_i hn
  have hne := h.sector.hx.unequal
    (show Phase h.sector.Y (-h.sector.x) by rw [← he];exact h.sector.hy) h.distinct.2.2
  have p := stock_XY h he hd (lt_of_le_of_ne (not_lt.mp hn) hne)
  rw [p.last_value,hw] at hY
  rw [Sector.rotatedY,he]
  exact hY

end Broken
end HeunSpectralTrees.LowContact.Motion
