module

public import HeunSpectralTrees.Periods.Slice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A single-valued expression for the initial primitive on the lifted cover -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex
open scoped Topology

variable {k : ℕ} {U D Y : ℂ}

def flatPrimitive (k : ℕ) (U D Y : ℂ) : ℂ :=
  U * Y / ((coneExponent k:ℂ) * D)

theorem flatPrimitive_power (hd : D ≠ 0)
    (he : (coneExponent k:ℂ)^k * U * D^k = Y^k) :
    flatPrimitive k U D Y ^ k = U ^ (k+1) := by
  have hv := ofReal_ne_zero.mpr (coneExponent_pos k).ne'
  rw [flatPrimitive,div_pow,mul_pow,mul_pow,← he,pow_succ]
  field_simp

theorem flatPrimitive_deriv_aux {P p u v : ℂ} (hk : 0 < k) (hu : U ≠ 0)
    (hh : P ^ k = U ^ (k+1)) (he : P = flatPrimitive k U D Y) (hd : D ≠ 0)
    (h : (k:ℂ)*P^(k-1)*p = ((k:ℂ)+1)*U^k*u)
    (hd' : u = D * v) : p = Y * v := by
  have hn : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have ha : (coneExponent k:ℂ) = ((k:ℂ)+1)/(k:ℂ) := by
    rw [coneExponent,ofReal_add,ofReal_div,ofReal_one,ofReal_natCast]
    field_simp
  have hm : P * P^(k-1) = P^k := by
    rw [← pow_succ',Nat.sub_add_cancel hk]
  have hv : (coneExponent k:ℂ) ≠ 0 := ofReal_ne_zero.mpr (coneExponent_pos k).ne'
  have ht : P * ((coneExponent k:ℂ) * D) = U * Y :=
    (eq_div_iff (mul_ne_zero hv hd)).mp he
  have hg : (k:ℂ) * P^k * p = ((k:ℂ)+1) * U^k * u * P := by
    rw [← hm]
    linear_combination P*h
  rw [hh,pow_succ,hd'] at hg
  have hb : (k:ℂ)+1 = (k:ℂ)*(coneExponent k:ℂ) := by
    rw [ha,mul_div_cancel₀ _ hn]
  rw [hb] at hg
  apply mul_left_cancel₀ (mul_ne_zero hn (pow_ne_zero (k+1) hu))
  rw [pow_succ,hg]
  linear_combination (k:ℂ)*U^k*v*ht

theorem flatPrimitive_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {u H : 𝕜 → ℂ} {x : 𝕜} {v : ℂ}
    (hk : 0 < k) (hu : u x ≠ 0) (hd : D ≠ 0)
    (h : DifferentiableAt 𝕜 H x) (h' : HasDerivAt u (D * v) x)
    (he : H x = flatPrimitive k (u x) D Y)
    (hp : ∀ᶠ w in 𝓝 x, H w ^ k = u w ^ (k+1)) :
    HasDerivAt H (Y*v) x := by
  have e := (h.hasDerivAt.fun_pow k).unique ((h'.fun_pow (k+1)).congr_of_eventuallyEq hp)
  rw [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] at e
  exact h.hasDerivAt.congr_deriv
    (flatPrimitive_deriv_aux hk hu hp.self_of_nhds he hd e rfl)

end HeunSpectralTrees.Periods
