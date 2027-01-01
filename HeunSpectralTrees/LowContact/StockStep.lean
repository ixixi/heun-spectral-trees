module

public import HeunSpectralTrees.LowContact.StockValue

@[expose] public section

/-! # The specified stock beyond the nearer tip -/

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

def stepAngle (b : Bool) (c : ℝ) := if b then -(π*c) else π*c

def Step (b : Bool) (i : Pole) (q : Pole → ℂ) (j l : Pole) (c : ℝ) :=
  LowRadial.tilt q (index b i j) (index b i l) = stepAngle b c / 2

theorem step_turn (b : Bool) (c : ℝ) :
    view b (Complex.exp (((stepAngle b c : ℂ)*Complex.I)*(-((4:ℂ)⁻¹)))) = turn (c/4) := by
  cases b
  · rw [view_false,turn,← Complex.exp_conj,stepAngle,ite_eq_right Bool.false_ne_true]
    simp only [map_mul,map_neg,map_inv₀,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
    congr 1;push_cast;ring
  rw [view_true,turn,stepAngle,ite_eq_left rfl]
  congr 1;push_cast;ring

theorem stock_neg (hx : 0 < x) (hc : c=1 ∨ c= -1)
    (he : 1-(t:ℂ)*site b i q j/site b i q l = -(x:ℂ)) (hs : Step b i q j l c) :
    stock b i q j l t = turn (c/4) * ↑(x^(-((4:ℝ)⁻¹))) := by
  have ha := viewed_negative ((stock_argument (b := b) (i := i) (q := q) (j := j)
    (l := l) (t := t)).trans he)
  have hh : stepAngle b c = π ∨ stepAngle b c = -π := by
    rcases hc with rfl|rfl <;> cases b <;> simp [stepAngle]
  rw [stock,sheet_neg hx ha hh hs,Nat.cast_ofNat,inverse_power hx,map_mul,view_real,step_turn]

theorem after_stock (hj : Phase (site b i q j) a) (hl : Phase (site b i q l) a)
    (he : taken b i q l < t * taken b i q j) (hc : c=1 ∨ c= -1)
    (hs : Step b i q j l c) :
    stock b i q j l t = turn (c/4)*↑((t*taken b i q j/taken b i q l-1)^(-((4:ℝ)⁻¹))) := by
  refine stock_neg (sub_pos.mpr ((lt_div_iff₀ (taken_pos _ _ _ _)).mpr (by rwa [one_mul]))) hc ?_ hs
  rw [pair_factor hj hl,← Complex.ofReal_neg,neg_sub]

end Broken
end HeunSpectralTrees.LowContact.Motion
