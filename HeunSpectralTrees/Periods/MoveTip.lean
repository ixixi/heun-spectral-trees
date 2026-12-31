module

public import HeunSpectralTrees.Periods.Action
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Resolving the moving endpoint by the coordinate x^k -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {w s : ℂ} {G F : ℂ → ℂ}

def tipZ (k : ℕ) (w s : ℂ) (x : ℝ) := s+(x:ℂ)^k*(w-s)
def tipY (k : ℕ) (w : ℂ) (G F : ℂ → ℂ) (s : ℂ) (x : ℝ) :=
  (x:ℂ)*G s*F (tipZ k w s x)

def tipOmega (k : ℕ) (w : ℂ) (G F : ℂ → ℂ) (s : ℂ) (x : ℝ) :=
  (k:ℂ)*(x:ℂ)^k*(w-s)*G s*F (tipZ k w s x)

def tipEta (k : ℕ) (w : ℂ) (G F : ℂ → ℂ) (s : ℂ) (x : ℝ) :=
  G s*F (tipZ k w s x)

def tipChange (k : ℕ) (w : ℂ) (G F : ℂ → ℂ) (s : ℂ) (x : ℝ) :=
  -(k+1:ℂ)*(x:ℂ)^k*G s*F (tipZ k w s x) +
    (k:ℂ)*(x:ℂ)^k*(w-s)*G s*(1-(x:ℂ)^k)*deriv F (tipZ k w s x)

theorem tip_cover (k : ℕ) (Q : ℂ[X]) (x : ℝ) (hg : G s ^ k = w-s)
    (hf : Q.eval (tipZ k w s x) * F (tipZ k w s x)^k = 1) :
    Q.eval (tipZ k w s x) * tipY k w G F s x ^ k = tipZ k w s x - s := by
  rw [tipY,mul_pow,mul_pow,hg,mul_left_comm,hf,mul_one,tipZ,add_sub_cancel_left]

theorem tipZ_derivative (k : ℕ) (w s : ℂ) (x : ℝ) :
    HasDerivAt (tipZ k w s) ((k:ℂ)*(x:ℂ)^(k-1)*(w-s)) x := by
  have hd : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  apply ((((hd.fun_pow k).mul_const (w-s)).const_add s)).congr_deriv
  ring

theorem tip_omega (hk : 0 < k) (w s : ℂ) (G F : ℂ → ℂ) (x : ℝ) :
    omegaDensity (tipZ k w s) (tipY k w G F s) x = tipOmega k w G F s x := by
  rw [omegaDensity,tipY,tipOmega,(tipZ_derivative k w s x).deriv]
  have h : (x:ℂ)^(k-1)*x = (x:ℂ)^k := by rw [← pow_succ,Nat.sub_add_cancel hk]
  calc
    _ = (k:ℂ)*((x:ℂ)^(k-1)*x)*(w-s)*G s*F (tipZ k w s x) := by ring
    _ = _ := by rw [h]

theorem tip_eta (hk : 0 < k) (hw : w-s ≠ 0) (G F : ℂ → ℂ) {x : ℝ} (hx : 0 < x) :
    (k:ℂ)⁻¹ * pathDensity s (tipZ k w s) (tipY k w G F s) x = tipEta k w G F s x := by
  have hn : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hk' : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [pathDensity,div_mul_eq_mul_div,← omegaDensity,tip_omega hk,tipOmega,tipEta,
    show tipZ k w s x - s = (x:ℂ)^k*(w-s) by rw [tipZ,add_sub_cancel_left]]
  field_simp

theorem tip_change (hk : 0 < k) (hw : w-s ≠ 0) {x : ℝ}
    (hg : HasDerivAt G (-(k:ℂ)⁻¹ * G s/(w-s)) s)
    (hf : DifferentiableAt ℂ F (tipZ k w s x)) :
    HasDerivAt (fun u => tipOmega k w G F u x) (tipChange k w G F s x) s := by
  have hz : HasDerivAt (fun u => tipZ k w u x) (1-(x:ℂ)^k) s := by
    simpa only [tipZ,mul_neg,mul_one,sub_eq_add_neg] using
      (hasDerivAt_id' s).fun_add (((hasDerivAt_id' s).const_sub w).const_mul ((x:ℂ)^k))
  have hd := ((((hasDerivAt_id' s).const_sub w).const_mul ((k:ℂ)*(x:ℂ)^k)).fun_mul hg).fun_mul
    (hf.hasDerivAt.comp s hz)
  apply hd.congr_deriv
  have hk' : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp only [tipChange,Function.comp_apply]
  field_simp
  ring

theorem tip_boundary (hk : 0 < k) (G : ℂ → ℂ) {x : ℝ}
    (hf : DifferentiableAt ℂ F (tipZ k w s x)) :
    HasDerivAt (fun u : ℝ => (u:ℂ)*(1-(u:ℂ)^k)*G s*F (tipZ k w s u))
      (tipChange k w G F s x + tipEta k w G F s x) x := by
  have hi : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  have hd := ((hi.fun_mul ((hi.fun_pow k).const_sub 1)).mul_const (G s)).fun_mul
    (hf.hasDerivAt.comp x (tipZ_derivative k w s x))
  apply hd.congr_deriv
  have h : (x:ℂ)^(k-1)*x = (x:ℂ)^k := by rw [← pow_succ,Nat.sub_add_cancel hk]
  simp only [tipChange,tipEta,Function.comp_apply]
  generalize deriv F (tipZ k w s x) = p
  generalize F (tipZ k w s x) = q
  rw [← h]
  ring

end HeunSpectralTrees.Periods
