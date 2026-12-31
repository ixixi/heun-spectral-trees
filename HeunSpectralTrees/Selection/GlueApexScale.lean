module

public import HeunSpectralTrees.Selection.GlueApexDirection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exponential parametrization of the punctured initial wedge
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open scoped Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {D z : ℂ}

def leftEnd : Filter ℂ := comap Complex.re atBot

def wedgeParameter (k : ℕ) (D z : ℂ) := endParameter D ((stretch k:ℂ) * z)

def wedgeInverse (k : ℕ) (G : ℂ → ℂ) (D z : ℂ) := G (wedgeParameter k D z)

theorem stretch_dual (hk : 0 < k) : (coneExponent k:ℂ) * (stretch k:ℂ) = 1 := by
  have hn : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  rw [stretch,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_add,Complex.ofReal_natCast,
    Complex.ofReal_one,← mul_div_assoc,exponent_eq hk,div_self hn]

theorem wedgeParameter_nonzero (hd : D^(k+1) = 1) (z : ℂ) :
    wedgeParameter k D z ≠ 0 := by
  apply endParameter_nonzero
  intro e
  rw [e,zero_pow (Nat.succ_ne_zero _)] at hd
  exact zero_ne_one hd

theorem wedgeParameter_pow (hd : D^(k+1) = 1) (z : ℂ) :
    wedgeParameter k D z ^ (k+1) = Complex.exp z ^ k := by
  have hn : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  rw [wedgeParameter,endParameter,mul_pow,hd,one_mul,← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul]
  congr 1
  rw [stretch,Nat.cast_add,Nat.cast_one,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  field_simp

theorem wedgeParameter_deriv (k : ℕ) (D z : ℂ) :
    HasDerivAt (wedgeParameter k D) (wedgeParameter k D z * (stretch k:ℂ)) z := by
  convert! (((hasDerivAt_id' z).const_mul (stretch k:ℂ)).cexp.const_mul D) using 1
  unfold wedgeParameter endParameter
  ring

theorem wedgeParameter_line (k : ℕ) (D : ℂ) (s y : ℝ) :
    wedgeParameter k D (onLine y s) =
      phase (stretch k*y) * D * (departureScale k (Real.exp s):ℂ) := by
  have he : (stretch k:ℂ)*onLine y s = onLine (stretch k*y) (stretch k*s) := by
    simp only [onLine,Complex.ofReal_mul]; ring
  have hs : departureScale k (Real.exp s) = Real.exp (stretch k*s) := by
    rw [departureScale,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,mul_comm]
    rfl
  rw [wedgeParameter,he,endParameter_line,hs,mul_comm]

theorem wedgeParameter_limit (hk : 0 < k) (D : ℂ) :
    Tendsto (wedgeParameter k D) leftEnd (𝓝 0) := by
  have hr : Tendsto Complex.re leftEnd atBot := tendsto_comap
  have he := Real.tendsto_exp_atBot.comp (hr.const_mul_atBot (stretch_pos hk))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [wedgeParameter,endParameter,norm_mul,Complex.norm_exp,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Function.comp_apply,mul_zero] using
    he.const_mul ‖D‖

end HeunSpectralTrees.Selection
