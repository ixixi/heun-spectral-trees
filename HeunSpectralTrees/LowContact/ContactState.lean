module

public import HeunSpectralTrees.LowContact.WeightRotation
public import HeunSpectralTrees.LowContact.MatchContinuation

@[expose] public section

/-! # The two reversible updates of the continued axis state -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i : Fin (k+1)}

theorem matches_left (hk : 1 < k) (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (hr : (Q i).re < (Q (i+1)).re) (A : Fin (k+1) → Arm) (C : ℂ) :
    Matches none A Q C ↔ Matches (some (true,i)) A (swapLog Q i) C := by
  unfold Matches
  simp only [Acts,scalar_swap (k := k) (by omega),weight_left hk hQ h hr]

theorem matches_right (hk : 1 < k) (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (hr : (Q (i+1)).re < (Q i).re) (A : Fin (k+1) → Arm) (C : ℂ) :
    Matches none A Q C ↔ Matches (some (false,i)) A (swapLog Q i) C := by
  unfold Matches
  simp only [Acts,scalar_swap (k := k) (by omega),weight_right hk hQ h hr]

theorem matches_swap (hk : 1 < k) (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (b : Bool) (hr : if b then (Q i).re < (Q (i+1)).re else (Q (i+1)).re < (Q i).re)
    (A : Fin (k+1) → Arm) (C : ℂ) :
    Matches none A Q C ↔ Matches (some (b,i)) A (swapLog Q i) C := by
  cases b
  · exact matches_right hk hQ h hr A C
  exact matches_left hk hQ h hr A C

end Broken
end HeunSpectralTrees.LowContact.Motion
