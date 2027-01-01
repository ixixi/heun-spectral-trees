module

public import HeunSpectralTrees.LowContact.TripleInside
public import HeunSpectralTrees.Finite.LowStock

@[expose] public section

/-! # Real factors of a normalized stock -/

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

def taken (b : Bool) (i : Pole) (q : Pole → ℂ) (j : Pole) := ‖site b i q j‖

theorem taken_pos (b : Bool) (i : Pole) (q : Pole → ℂ) (j : Pole) :
    0 < taken b i q j := norm_pos_iff.mpr (site_ne _ _ _ _)

theorem viewed_real {z : ℂ} (hz : view b z = ↑x) : z = ↑x :=
  (view b).injective (by rw [view_real,hz])

theorem viewed_negative {z : ℂ} (hz : view b z = -(x:ℂ)) : z = -(x:ℂ) :=
  (view b).injective (by rw [map_neg,view_real,hz])

theorem inverse_power (hx : 0 < x) :
    (x:ℂ)^(-((4:ℂ)⁻¹)) = ↑(x^(-((4:ℝ)⁻¹))) := by
  rw [Complex.ofReal_cpow hx.le,Complex.ofReal_neg,Complex.ofReal_inv,Complex.ofReal_ofNat]

theorem stock_pos (hQ : Good q) (hx : 0 < x)
    (he : 1-(t:ℂ)*site b i q j/site b i q l = x) :
    stock b i q j l t = ↑(x^(-((4:ℝ)⁻¹))) := by
  have ha := viewed_real ((stock_argument (b := b) (i := i) (q := q) (j := j)
    (l := l) (t := t)).trans he)
  rw [stock,sheet_pos hQ hx ha,Nat.cast_ofNat,inverse_power hx,view_real]

theorem pair_factor (hj : Phase (site b i q j) a) (hl : Phase (site b i q l) a) :
    1-(t:ℂ)*site b i q j/site b i q l = ↑(1 - t * taken b i q j/taken b i q l) := by
  rw [mul_div_assoc,hj.ratio hl,mul_div_assoc]
  push_cast
  rfl

theorem before_stock (hQ : Good q) (hj : Phase (site b i q j) a)
    (hl : Phase (site b i q l) a) (he : t * taken b i q j < taken b i q l) :
    stock b i q j l t = ↑((1-t*taken b i q j/taken b i q l)^(-((4:ℝ)⁻¹))) :=
  stock_pos hQ (sub_pos.mpr ((div_lt_one (taken_pos _ _ _ _)).mpr he)) (pair_factor hj hl)

end Broken
end HeunSpectralTrees.LowContact.Motion
