module

public import HeunSpectralTrees.Periods.Operator
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The exact differential in the period equation

Work on an ordinary local branch of the cyclic cover. No choice of a global
cut is needed. The calculations below differentiate the defining equation
of the cover in both variables and do not assume a differential equation
for the chosen branch or for its periods.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Finset
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {y : ℂ → ℂ}

/-- Differentiating the cover at fixed spatial position. -/
theorem cover_parameter_derivative (hk : 2 ≤ k) (hzt : z - t ≠ 0)
    (hy : DifferentiableAt ℂ y t)
    (he : ∀ᶠ s in 𝓝 t, Q.eval z * y s ^ k = z - s) :
    HasDerivAt y (-(k : ℂ)⁻¹ * y t / (z - t)) t := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast show k ≠ 0 by omega
  have hd := ((hy.hasDerivAt.fun_pow k).const_mul (Q.eval z)).congr_of_eventuallyEq
    (show (fun s => z - s) =ᶠ[𝓝 t] (fun s => Q.eval z * y s ^ k) from he.mono fun _ h => h.symm)
  have eq := hd.unique ((hasDerivAt_id' t).const_sub z)
  have hp : y t ^ (k - 1) * y t = y t ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ k by omega)]
  have hs : ((k : ℂ) * (z - t)) * deriv y t = -y t := by
    calc
      _ = (Q.eval z * (k * y t ^ (k - 1) * deriv y t)) * y t := by
        rw [← he.self_of_nhds, ← hp]
        ring
      _ = _ := by rw [eq]; ring
  convert hy.hasDerivAt using 1
  field_simp
  linear_combination -hs

/-- The derivative of the one-form coefficient with respect to the parameter. -/
theorem kernel_parameter_derivative (hk : 2 ≤ k) (hzt : z - t ≠ 0)
    (hy : DifferentiableAt ℂ y t)
    (he : ∀ᶠ s in 𝓝 t, Q.eval z * y s ^ k = z - s) :
    HasDerivAt (fun s => y s / (z - s))
      (alpha k * (y t / (z - t)) / (z - t)) t := by
  have h := (cover_parameter_derivative hk hzt hy he).fun_div
    ((hasDerivAt_id' t).const_sub z) hzt
  convert h using 1
  unfold alpha
  field_simp
  ring

/-- The iterated local calculation for the kernel, valid for every branch. -/
theorem kernel_iteratedDeriv (hk : 2 ≤ k) (hzt : z - t ≠ 0)
    (hy : ∀ᶠ s in 𝓝 t, DifferentiableAt ℂ y s)
    (he : ∀ᶠ s in 𝓝 t, Q.eval z * y s ^ k = z - s) (r : ℕ) :
    iteratedDeriv r (fun s => y s / (z - s)) t =
      rising (alpha k) r * (y t / (z - t)) / (z - t) ^ r := by
  let f := fun s => y s / (z - s)
  have hn : ∀ᶠ s in 𝓝 t, z - s ≠ 0 :=
    (continuousAt_const.sub continuousAt_id).eventually_ne hzt
  have hall : ∀ n : ℕ, iteratedDeriv n f =ᶠ[𝓝 t]
      fun s => rising (alpha k) n * f s / (z - s) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      filter_upwards [hn, hy, he.eventually_nhds, ih.eventually_nhds] with u hu hdu heu ih'
      have hd : HasDerivAt f (alpha k * f u / (z - u)) u :=
        kernel_parameter_derivative hk hu hdu heu
      have hp := ((hasDerivAt_id' u).const_sub z).fun_pow n
      have h := (hd.const_mul (rising (alpha k) n)).fun_div hp (pow_ne_zero n hu)
      rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq ih', h.deriv, rising_succ]
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ]
        field_simp
        ring
  exact (hall r).self_of_nhds

/-- Substitution of the parameter derivatives in the finite operator.
The factor with negative exponent is written as a reciprocal. -/
theorem pfOperator_kernel (hk : 2 ≤ k) (hQ : Q.natDegree ≤ k + 1)
    (hzt : z - t ≠ 0) (hy : ∀ᶠ s in 𝓝 t, DifferentiableAt ℂ y s)
    (he : ∀ᶠ s in 𝓝 t, Q.eval z * y s ^ k = z - s) :
    pfOperator k Q (fun s => y s / (z - s)) t =
      (((k : ℂ) + 1) * Q.eval z - (z - t) * Q.derivative.eval z) *
        (y t / (z - t)) / (z - t) ^ k := by
  rw [← weighted_taylor hQ, Finset.sum_mul, div_eq_mul_inv (∑ _ ∈ _, _), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hr := rising_alpha_ne_zero hk (k - j)
  have hfac : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hpow : (z - t) ^ k = (z - t) ^ (k - j) * (z - t) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjk]
  rw [iterDerivative_eval, kernel_iteratedDeriv hk hzt hy he, hpow]
  field_simp

/-- Numerator identity for the spatial derivative, without dividing by the
polynomial value or the branch value. -/
theorem cover_spatial_identity (hk : 2 ≤ k)
    (hy : DifferentiableAt ℂ y z)
    (he : ∀ᶠ w in 𝓝 z, Q.eval w * y w ^ k = w - t) :
    (Q.derivative.eval z * y z + Q.eval z * ((k : ℂ) * deriv y z)) * (z - t) =
      Q.eval z * y z := by
  have hd := ((Q.hasDerivAt z).fun_mul (hy.hasDerivAt.fun_pow k)).congr_of_eventuallyEq
    (show (fun w => w - t) =ᶠ[𝓝 z] (fun w => Q.eval w * y w ^ k) from he.mono fun _ h => h.symm)
  have eq := hd.unique ((hasDerivAt_id' z).sub_const t)
  have hp : y z ^ (k - 1) * y z = y z ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ k by omega)]
  calc
    _ = (Q.derivative.eval z * y z ^ k +
        Q.eval z * (k * y z ^ (k - 1) * deriv y z)) * (Q.eval z * y z) := by
      rw [← he.self_of_nhds, ← hp]
      ring
    _ = _ := by rw [eq]; ring

/-- Exact differential for the integrand in Proposition 2.1. The hypotheses
are the defining cover relation and differentiability on an ordinary chart. -/
theorem pf_exact_differential (hk : 2 ≤ k) (hQ : Q.natDegree ≤ k + 1)
    (hzt : z - t ≠ 0) (Y : ℂ → ℂ → ℂ)
    (ht : ∀ᶠ s in 𝓝 t, DifferentiableAt ℂ (Y z) s)
    (het : ∀ᶠ s in 𝓝 t, Q.eval z * Y z s ^ k = z - s)
    (hz : DifferentiableAt ℂ (fun w => Y w t) z)
    (hez : ∀ᶠ w in 𝓝 z, Q.eval w * Y w t ^ k = w - t) :
    HasDerivAt (fun w => Q.eval w * Y w t / (w - t) ^ k)
      (-alpha k * pfOperator k Q (fun s => Y z s / (z - s)) t) z := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast show k ≠ 0 by omega
  have hp : (z - t) ^ (k - 1) * (z - t) = (z - t) ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ k by omega)]
  have hs := cover_spatial_identity hk hz hez
  have h := ((Q.hasDerivAt z).fun_mul hz.hasDerivAt).fun_div
    (((hasDerivAt_id' z).sub_const t).fun_pow k) (pow_ne_zero k hzt)
  rw [pfOperator_kernel hk hQ hzt ht het]
  convert h using 1
  unfold alpha
  rw [← hp]
  field_simp
  linear_combination -hs

end HeunSpectralTrees.Periods

