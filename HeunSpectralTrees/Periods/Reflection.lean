module

public import HeunSpectralTrees.Geometry.NoTip
public import HeunSpectralTrees.Geometry.Ray
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Reflection in an arm of the symmetric example -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Geometry Polynomial MeasureTheory Filter Set
open scoped Topology Real ComplexConjugate

variable {k : ℕ} {ζ t : ℂ} {Q : ℂ[X]}

def reflectArm (ζ z : ℂ) := ζ^2 * conj z

@[fun_prop] theorem continuous_reflectArm (ζ : ℂ) : Continuous (reflectArm ζ) := by
  unfold reflectArm
  fun_prop

theorem unit_conj (hζ : ‖ζ‖ = 1) : ζ * conj ζ = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ, one_pow,Complex.ofReal_one]

theorem reflect_twice (hζ : ‖ζ‖ = 1) (z : ℂ) : reflectArm ζ (reflectArm ζ z) = z := by
  rw [reflectArm,reflectArm,map_mul,map_pow,starRingEnd_self_apply,← mul_assoc,
    ← mul_pow,unit_conj hζ,one_pow,one_mul]

theorem reflect_fixed (hζ : ‖ζ‖ = 1) (x : ℝ) : reflectArm ζ (x*ζ) = x*ζ := by
  rw [reflectArm,map_mul,Complex.conj_ofReal]
  calc
    _ = x*ζ * (ζ * conj ζ) := by ring
    _ = _ := by rw [unit_conj hζ, mul_one]

theorem reflect_norm (hζ : ‖ζ‖ = 1) (z : ℂ) : ‖reflectArm ζ z‖ = ‖z‖ := by
  simp [reflectArm,norm_pow,hζ]

theorem arm_eval (hQ : Q = X^(k+1)-X) (z : ℂ) : Q.eval z = z*(z^k-1) := by
  simp [hQ,pow_succ]
  ring

theorem arm_multiplicity (hk : 2 ≤ k) (hQ : Q = X^(k+1)-X) (hm : Q.Monic) (z : ℂ) :
    Q.rootMultiplicity z < k := by
  by_contra! h
  obtain ⟨hz,hd⟩ := (one_lt_rootMultiplicity_iff_isRoot hm.ne_zero).mp
    (show 1 < Q.rootMultiplicity z by omega)
  rw [Polynomial.IsRoot.def,arm_eval hQ,mul_eq_zero,sub_eq_zero] at hz
  rw [Polynomial.IsRoot.def,hQ,derivative_sub,derivative_X_pow,derivative_X,Nat.add_sub_cancel,
    eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_one] at hd
  rcases hz with rfl|he
  · simp [zero_pow (by omega : k ≠ 0)] at hd
  · have hk' : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [he,hk'] at hd

theorem reflect_eval (hQ : Q = X^(k+1)-X) (hp : ζ^k = 1) (z : ℂ) :
    Q.eval (reflectArm ζ z) = reflectArm ζ (Q.eval z) := by
  have h : (ζ^2)^k = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hp,one_pow]
  rw [arm_eval hQ,arm_eval hQ,reflectArm,reflectArm,mul_pow,h,one_mul,
    map_mul,map_sub,map_pow,map_one,mul_assoc]

theorem reflect_ratio (hQ : Q = X^(k+1)-X) (hp : ζ^k = 1) (hζ : ‖ζ‖ = 1)
    (ht : reflectArm ζ t = t) (z : ℂ) :
    (reflectArm ζ z - t) / Q.eval (reflectArm ζ z) = conj ((z-t)/Q.eval z) := by
  have hn : ζ ≠ 0 := norm_ne_zero_iff.mp (hζ ▸ one_ne_zero)
  rw [reflect_eval hQ hp,map_div₀,map_sub]
  rw [show reflectArm ζ z - t = ζ^2 * (conj z-conj t) by
    rw [mul_sub,← show reflectArm ζ t = ζ^2 * conj t from rfl,ht];rfl]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hn)

theorem reflect_density (hQ : Q = X^(k+1)-X) (hp : ζ^k = 1) (hζ : ‖ζ‖ = 1)
    (ht : reflectArm ζ t = t) (z : ℂ) :
    density k Q t (reflectArm ζ z) = density k Q t z := by
  rw [density,density,reflect_ratio hQ hp hζ ht,Complex.norm_conj]

theorem reflect_cpow (k : ℕ) (z : ℂ) :
    (conj z ^ (1/(k:ℂ))).re = (z ^ (1/(k:ℂ))).re := by
  by_cases h : z.arg = π
  · have he : conj z = z := by
      rw [Complex.ext_iff]
      simp [(Complex.arg_eq_pi_iff.mp h).2]
    rw [he]
  · rw [Complex.conj_cpow _ _ h,Complex.conj_re,map_div₀,map_one,map_natCast]

theorem reflect_height (hQ : Q = X^(k+1)-X) (hp : ζ^k = 1) (hζ : ‖ζ‖ = 1)
    (ht : reflectArm ζ t = t) (z : ℂ) :
    endHeight k Q t (reflectArm ζ z) = endHeight k Q t z := by
  rw [endHeight,endHeight,reflect_norm hζ]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  dsimp only
  have hum : (u:ℂ)*reflectArm ζ z = reflectArm ζ (u*z) := by
    simp only [reflectArm,map_mul,Complex.conj_ofReal]; ring
  have he : reflectArm ζ (u*z) ^ k = conj ((u*z)^k) := by
    rw [reflectArm,mul_pow,← pow_mul,Nat.mul_comm,pow_mul,hp,one_pow,one_mul,map_pow]
  rw [hum,mul_div_assoc,reflect_ratio hQ hp hζ ht,he,← map_mul,reflect_cpow,mul_div_assoc]

end HeunSpectralTrees.Periods
