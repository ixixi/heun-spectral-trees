module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Ratios of successive derivatives

The spectral counting measure has denominator n + 1. The root multiset of
the j-th derivative used here has cardinality n - j. The product rule below
keeps the latter normalization explicit even when the degree varies.
-/

@[expose] public noncomputable section

open Polynomial Filter Topology

namespace HeunSpectralTrees.Selection

/-- Iterate the formal derivative before evaluating in the plane. -/
def jet (S : ℂ[X]) (j : ℕ) : ℂ[X] := derivative^[j] S

@[simp] theorem jet_zero (S : ℂ[X]) : jet S 0 = S := rfl

theorem jet_succ (S : ℂ[X]) (j : ℕ) : jet S (j+1) = derivative (jet S j) :=
  Function.iterate_succ_apply' derivative j S

@[simp] theorem natDegree_jet (S : ℂ[X]) (j : ℕ) :
    (jet S j).natDegree = S.natDegree - j := by
  induction j with
  | zero => simp
  | succ j ih => rw [jet_succ, natDegree_derivative, ih, Nat.sub_sub]

theorem card_roots_jet (S : ℂ[X]) (j : ℕ) :
    (jet S j).roots.card = S.natDegree - j := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_jet]

theorem jet_ne_zero {S : ℂ[X]} {j : ℕ} (hj : j < S.natDegree) : jet S j ≠ 0 := by
  intro h
  have hd := natDegree_jet S j
  rw [h, natDegree_zero] at hd
  omega

/-- Cauchy transform of the normalized zero multiset, off the roots.
All roots are counted with algebraic multiplicity. -/
def zeroTransform (S : ℂ[X]) (z : ℂ) : ℂ :=
  (S.roots.map (fun x ↦ 1 / (z - x))).sum / (S.natDegree : ℂ)

theorem zeroTransform_jet {S : ℂ[X]} {z : ℂ} {j : ℕ} (hz : (jet S j).eval z ≠ 0) :
    zeroTransform (jet S j) z =
      (jet S (j+1)).eval z / (((S.natDegree - j : ℕ) : ℂ) * (jet S j).eval z) := by
  rw [zeroTransform, ← (IsAlgClosed.splits _).eval_derivative_div_eval_of_ne_zero hz,
      jet_succ, natDegree_jet, div_div, mul_comm]

/-- A factor scaled to the original degree. -/
def factor (S : ℂ[X]) (z : ℂ) (j : ℕ) : ℂ :=
  ((S.natDegree - j : ℕ) : ℂ) / (S.natDegree : ℂ) * zeroTransform (jet S j) z

theorem factor_eq {S : ℂ[X]} {z : ℂ} {j : ℕ} (hj : j < S.natDegree)
    (hz : (jet S j).eval z ≠ 0) :
    factor S z j = (jet S (j+1)).eval z / ((S.natDegree : ℂ) * (jet S j).eval z) := by
  have hd : (S.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd' : ((S.natDegree - j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [factor, zeroTransform_jet hz]
  field_simp

/-- The normalized j-th derivative as a product. The last derivative may vanish.
The hypothesis on the denominators will be removed almost everywhere. -/
theorem prod_factor {S : ℂ[X]} {z : ℂ} {j : ℕ} (hj : j ≤ S.natDegree)
    (hz₀ : S.eval z ≠ 0) (hz : ∀ l < j, (jet S l).eval z ≠ 0) :
    ∏ l ∈ Finset.range j, factor S z l =
      (jet S j).eval z / ((S.natDegree : ℂ) ^ j * S.eval z) := by
  induction j with
  | zero => simp [hz₀]
  | succ j ih =>
    have hh : j < S.natDegree := hj
    have hd : (S.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hzj := hz j (by omega)
    rw [Finset.prod_range_succ, ih hh.le (fun l hl ↦ hz l (by omega)), factor_eq hh hzj, pow_succ]
    field_simp

theorem tendsto_degree_factor {S : ℕ → ℂ[X]}
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop) (j : ℕ) :
    Tendsto (fun i ↦ (((S i).natDegree - j : ℕ) : ℂ) / ((S i).natDegree : ℂ))
      atTop (𝓝 1) := by
  have h : Tendsto (fun i ↦ ((S i).natDegree : ℂ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp hd
  have h' := (tendsto_const_nhds (x := (1 : ℂ))).sub
    ((tendsto_const_nhds (x := (j : ℂ))).mul h)
  rw [mul_zero, sub_zero] at h'
  refine h'.congr' ?_
  filter_upwards [hd.eventually (eventually_ge_atTop (j+1))] with i hi
  have hpos : ((S i).natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub (show j ≤ (S i).natDegree by omega)]
  field_simp

theorem tendsto_prod_factor {S : ℕ → ℂ[X]} {z : ℂ} {c : ℕ → ℂ} {j : ℕ}
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    (hc : ∀ l < j, Tendsto (fun i ↦ zeroTransform (jet (S i) l) z) atTop (𝓝 (c l))) :
    Tendsto (fun i ↦ ∏ l ∈ Finset.range j, factor (S i) z l)
      atTop (𝓝 (∏ l ∈ Finset.range j, c l)) := by
  refine tendsto_finsetProd (Finset.range j) fun l hl ↦ ?_
  simpa only [one_mul, factor] using (tendsto_degree_factor hd l).mul (hc l (Finset.mem_range.mp hl))

end HeunSpectralTrees.Selection
