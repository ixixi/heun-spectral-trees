module

public import HeunSpectralTrees.LowContact.PairedRecovery
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # Passing a three-arm identity to the reciprocal differential -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k : ℕ} {u : Fin (k+1) → ℂ}

def three (x y z : ℂ) : (Fin 3 → ℂ) →L[ℂ] ℂ :=
  x • ContinuousLinearMap.proj 0 - y • ContinuousLinearMap.proj 1 - z • ContinuousLinearMap.proj 2

theorem three_zero (x y z : ℂ) (v : Fin 3 → ℂ) :
    three x y z v = 0 ↔ x*v 0 = y*v 1 + z*v 2 := by
  change x*v 0 - y*v 1 - z*v 2 = 0 ↔ _
  rw [sub_eq_zero,sub_eq_iff_eq_add,add_comm (z*v 2)]

theorem recover_three (hu : ∀ j, u j ≠ 0)
    {a b c : Arm} (ha : Recovered u a) (hb : Recovered u b) (hc : Recovered u c)
    (x y z : ℂ) (he : ∀ n, x*a.moment n = y*b.moment n + z*c.moment n) :
    x*eta a = y*eta b + z*eta c := by
  let B : Fin (2+1) → Arm := ![a,b,c]
  have ht : ∀ j, Recovered u (B j) := by
    intro j
    fin_cases j
    · exact ha
    · exact hb
    exact hc
  have hv : Vanishes B (three x y z) := fun n => (three_zero _ _ _ _).mpr (he n)
  exact (three_zero _ _ _ _).mp (recover_relation hu ht hv)

end Broken
end HeunSpectralTrees.LowContact.Motion
