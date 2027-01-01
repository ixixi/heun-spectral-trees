module

public import HeunSpectralTrees.LowContact.StockStep
public import HeunSpectralTrees.Finite.LowMeasureBank

@[expose] public section

/-! # Scale and direction of each part of a two-tip cut -/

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

theorem weighted_site (hj : Phase (site b i q j) a) (ht : 0 < t) :
    site b i q j * liftPow ((t:ℂ)*site b i q j) a (4:ℝ)⁻¹ =
      turn (5*a/4) * (taken b i q j:ℂ) * ↑((t*taken b i q j)^((4:ℝ)⁻¹)) := by
  have he : 0 < t*taken b i q j := mul_pos ht (taken_pos _ _ _ _)
  have hz : Real.log (t*taken b i q j) * (4:ℝ)⁻¹ =
      Real.log ((t*taken b i q j)^((4:ℝ)⁻¹)) := by rw [Real.log_rpow he];ring
  have hh : liftPow ((t:ℂ)*site b i q j) a (4:ℝ)⁻¹ =
      (↑((t*taken b i q j)^((4:ℝ)⁻¹)):ℂ)*turn (a*(4:ℝ)⁻¹) := by
    rw [liftPow,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le,← Complex.ofReal_mul]
    rw [show ‖site b i q j‖ = taken b i q j from rfl,hz,
      Complex.exp_add,← Complex.ofReal_exp,Real.exp_log (Real.rpow_pos_of_pos he _)]
    rfl
  rw [hh,show 5*a/4 = a+a*4⁻¹ by ring,turn_add]
  calc
    _ = ((taken b i q j:ℂ)*turn a)*((↑((t*taken b i q j)^((4:ℝ)⁻¹)):ℂ)*
        turn (a*(4:ℝ)⁻¹)) := congrArg (· * _) hj.2
    _ = _ := by ring

structure StockPair (b : Bool) (i : Pole) (q : Pole → ℂ) (j l : Pole) (a c : ℝ)
    (F : ℝ → ℂ) : Prop where
  good : Good q
  before : Phase (site b i q j) a
  beyond : Phase (site b i q l) a
  edge : Step b i q l j c
  sign : c=1 ∨ c= -1
  ordered : taken b i q j < taken b i q l
  initial : bearing b i q j = a
  final : bearing b i q l = a
  product : ∀ u, u=j ∨ u=l → ∀ t ∈ core, (∏ m, stock b i q u m t) =
    stock b i q u j t * stock b i q u l t * F (t*taken b i q u)

end Broken
end HeunSpectralTrees.LowContact.Motion
