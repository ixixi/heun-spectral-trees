module

public import HeunSpectralTrees.LowContact.StockArrange

@[expose] public section

/-! # Removing the three remaining factors from each two-pole cut -/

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

theorem product_YX (hd : h.sector.d < h.sector.x)
    (hu : Phase (site b i q u) (-h.sector.x)) (ht : t ∈ core) :
    (∏ m, stock b i q u m t) =
      stock b i q u 0 t * stock b i q u 1 t *
      h.sector.factorYX (t*taken b i q u) := by
  let z := h.sector
  have hp := z.hd
  have hv := z.x_le
  have he := z.pos_u
  have hw := z.hu
  change z.d < z.x at hd
  have ha := slanted_stock (l := 3) h.good hu
    (show Phase (site b i q 3) 0 from z.ha) (by linarith) (by linarith) (by linarith) ht
  have hb := slanted_stock (l := 2) h.good hu
    (show Phase (site b i q 2) (-z.d) from z.hb) (by linarith) (by linarith) (by linarith) ht
  have hz := slanted_stock (l := 4) h.good hu
    (show Phase (site b i q 4) z.u from z.hz) (by linarith) (by linarith) (by linarith) ht
  rw [stock_five,ha,hb,hz]
  change _ = _ * trio _ (site b i q 3) (site b i q 2) (site b i q 4) _
  unfold trio
  ring

theorem product_XB (hd : h.sector.x < h.sector.y)
    (hu : Phase (site b i q u) (-h.sector.x)) (ht : t ∈ core) :
    (∏ m, stock b i q u m t) =
      stock b i q u 1 t * stock b i q u 2 t *
      h.sector.factorXB (t*taken b i q u) := by
  let z := h.sector
  have hp := h.ahead
  have hv := z.x_le
  have he := z.pos_u
  have hw := z.hu
  change 0 < z.d at hp
  have hi := z.hdx
  have hj := z.y_le
  change z.x < z.y at hd
  have ha := slanted_stock (l := 3) h.good hu
    (show Phase (site b i q 3) 0 from z.ha) (by linarith) (by linarith) (by linarith) ht
  have hb := slanted_stock (l := 0) h.good hu
    (show Phase (site b i q 0) (-z.y) from z.hy) (by linarith) (by linarith) (by linarith) ht
  have hz := slanted_stock (l := 4) h.good hu
    (show Phase (site b i q 4) z.u from z.hz) (by linarith) (by linarith) (by linarith) ht
  rw [stock_five,ha,hb,hz]
  change _ = _ * trio _ (site b i q 3) (site b i q 0) (site b i q 4) _
  unfold trio
  ring

end Broken
end HeunSpectralTrees.LowContact.Motion
