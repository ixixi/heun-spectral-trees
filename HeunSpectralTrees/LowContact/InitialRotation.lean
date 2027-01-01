module

public import HeunSpectralTrees.LowContact.InitialPoints

@[expose] public section

/-! # Cyclic symmetry of every radial moment at equal lengths -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {t : ℝ}

theorem regular_shift (k : ℕ) (i j : Fin (k+1)) (t : ℝ) :
    LowRadial.side (regular k) i (i+j) t = LowRadial.side (regular k) 0 j t := by
  rw [side_formula,side_formula,tip_zero,tip_add,mul_one,mul_comm (tips (regular k) i) (tips (regular k) j),mul_div_mul_right]
  all_goals exact tips_ne _ _

theorem kernel_shift (hk : 1 < k) (i : Fin (k+1)) (ht : 0 ≤ t) :
    LowRadial.kernel i (regular k) t = LowRadial.kernel 0 (regular k) t := by
  have h := regular_good hk
  rw [LowRadial.kernel,LowRadial.kernel,← Equiv.prod_comp (Equiv.addLeft i)]
  refine Finset.prod_congr rfl fun j _ => ?_
  change term i (regular k) t (i+j) = term 0 (regular k) t j
  by_cases e : j=0
  · simp [e,term]
  have hn : i+j ≠ i := fun h => e (add_left_cancel (h.trans (add_zero i).symm))
  rw [term,term,ite_eq_right hn,ite_eq_right e,sheet_eq h hn ht,sheet_eq h e ht,
    regular_shift]

theorem moment_rotation (hk : 1 < k) (i : Fin (k+1)) (n : ℕ) :
    radialMoment (regular k) i n =
      phase k (2*i.val) * tips (regular k) i ^ n * radialMoment (regular k) 0 n := by
  have hQ := tube_good (regular_good hk)
  rw [← raw_integral hQ,← raw_integral hQ,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [raw_formula hQ i n ht,raw_formula hQ 0 n ht,kernel_shift hk i ht.1.le,
    regular_zero,Complex.exp_zero,zero_div,Complex.exp_zero,
    ← initial_phase (by omega) i]
  unfold tips
  rw [pow_succ,mul_pow,pow_succ]
  ring

end Broken
end HeunSpectralTrees.LowContact.Motion
