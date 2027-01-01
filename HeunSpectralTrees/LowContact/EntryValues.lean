module

public import HeunSpectralTrees.LowContact.EntrySector

@[expose] public section

/-! # The three required axial values at the crossing -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low Finite.Low.Five
variable {b : Bool} {i j : Pole} {q : Pole → ℂ}

namespace ZeroGap
variable (h : ZeroGap b i q)
include h

theorem Z_value : value b i q 4 = h.frame.periodZ := by
  let s := h.frame
  have hd := s.hd
  have hx := s.hdx
  have hy := s.hxy
  have hu := s.pos_u
  have hz := s.hu
  have hw := s.y_le
  refine value_clear (b := b) (i := i) h.good 4 3 2 1 0 (by decide +kernel) ?_ ?_ ?_ ?_
  · exact separated s.hz s.ha (by linarith) (by linarith) (by linarith)
  · exact separated s.hz s.hb (by linarith) (by linarith) (by linarith)
  · exact separated s.hz s.hx (by linarith) (by linarith) (by linarith)
  · exact separated s.hz s.hy (by linarith) (by linarith) (by linarith)

theorem products {t : ℝ} (hu : Phase (site b i q j) 0) (ht : t ∈ core) :
    (∏ m, stock b i q j m t) =
      stock b i q j 3 t * stock b i q j 2 t *
      LowContact.three 4 h.frame.X h.frame.Y h.frame.Z (t*taken b i q j) := by
  let z := h.frame
  have hp : 0 < z.x := h.x_pos
  have hi := z.hxy
  have hv : z.y < 1 := h.y_lt
  have he := z.pos_u
  have hw := z.hu
  have ha := slanted_stock (l := 1) h.good hu
    (show Phase (site b i q 1) (-z.x) from z.hx) (by linarith) (by linarith) (by linarith) ht
  have hb := slanted_stock (l := 0) h.good hu
    (show Phase (site b i q 0) (-z.y) from z.hy) (by linarith) (by linarith) (by linarith) ht
  have hz := slanted_stock (l := 4) h.good hu
    (show Phase (site b i q 4) z.u from z.hz) (by linarith) (by linarith) (by linarith) ht
  rw [stock_five,ha,hb,hz]
  change _ = _ * LowContact.three 4 (site b i q 1) (site b i q 0) (site b i q 4) _
  simp only [slanted,turn_zero,div_one,LowContact.three,two]
  ring

theorem pair : StockPair b i q 3 2 0 (-1) (LowContact.three 4 h.frame.X h.frame.Y h.frame.Z) := by
  refine ⟨h.good,h.frame.ha,h.on_ray,reverse_step (j := 2) h.zero,.inr rfl,h.ordered,rfl,?_,?_⟩
  · change -(width b i q 2) = 0
    rw [h.zero,neg_zero]
  intro u hu t ht
  rcases hu with rfl|rfl
  · exact h.products (j := 3) h.frame.ha ht
  exact h.products h.on_ray ht

theorem AB : value b i q 3 = h.frame.entrance ∧
    value b i q 2 = h.frame.entrance + h.frame.present := by
  have hh := h.pair
  rw [hh.first_value,hh.last_value,show (5:ℝ)*0/4=0 by norm_num,turn_zero,one_mul,one_mul]
  exact ⟨rfl,rfl⟩

end ZeroGap

end Broken
end HeunSpectralTrees.LowContact.Motion
