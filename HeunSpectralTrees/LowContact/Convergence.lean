module
public import HeunSpectralTrees.LowContact.Four
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Absolute convergence of the off-axis radial integrals -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real Set MeasureTheory Filter

variable {Q P R S T : ℂ} {θ t α : ℝ}

theorem Separate.slit (h : Separate Q P) (ht : 0 ≤ t) :
    1-t*Q/P ∈ Complex.slitPlane := by
  rw [mul_div_assoc]
  rcases ht.eq_or_lt with e|ht
  · subst t;simp
  by_cases he : (Q/P).im=0
  · have hn : (Q/P).re < 0 := lt_of_not_ge fun hv => h (Complex.arg_eq_zero_iff.mpr ⟨hv,he⟩)
    exact .inl (by simp; nlinarith)
  · exact .inr (by simp [ht.ne',he])

theorem Separate.cont (h : Separate Q P) :
    ContinuousOn (fun t : ℝ => (1-t*Q/P)^(-((4:ℂ)⁻¹))) (Icc 0 1) := by
  intro t ht
  exact ((continuousAt_cpow_const (h.slit ht.1)).comp
    (f := fun r : ℝ => 1-r*Q/P) (by fun_prop)).continuousWithinAt

theorem lift_scale (hq : Q ≠ 0) (ht : 0 < t) :
    liftPow (t*Q) θ α = ((t:ℂ)^(α:ℂ))*liftPow Q θ α := by
  rw [liftPow,liftPow,Complex.cpow_def_of_ne_zero (by exact_mod_cast ht.ne' : (t:ℂ) ≠ 0),
    ← Complex.exp_add, norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le,
    Real.log_mul ht.ne' (norm_ne_zero_iff.mpr hq),Complex.ofReal_add,
    Complex.ofReal_log ht.le]
  congr 1
  ring

theorem four_converges (θ : ℝ) (hq : Q ≠ 0) (hp : Separate Q P) (hr : Separate Q R)
    (hs : Separate Q S) (hv : Separate Q T) :
    Integrable (fourDensity Q θ P R S T) pieceMeasure := by
  let f (t : ℝ) := Q * liftPow Q θ (4:ℝ)⁻¹ *
    ((1-t*Q/P)^(-((4:ℂ)⁻¹))) * ((1-t*Q/R)^(-((4:ℂ)⁻¹))) *
    ((1-t*Q/S)^(-((4:ℂ)⁻¹))) * ((1-t*Q/T)^(-((4:ℂ)⁻¹)))
  have hc : ContinuousOn f (Icc 0 1) :=
    (((continuousOn_const.mul hp.cont).mul hr.cont).mul hs.cont).mul hv.cont
  apply (beta_integrable (r := (4:ℝ)⁻¹) (s := -((4:ℝ)⁻¹)) (by norm_num)
    (by norm_num) hc).congr
  filter_upwards [on_piece] with t ht
  rw [fourDensity,lift_scale hq ht.1]
  dsimp only [beta,f]
  simp only [Complex.ofReal_neg,Complex.ofReal_inv,Complex.ofReal_ofNat]
  ring

end HeunSpectralTrees.LowContact
