module

public import HeunSpectralTrees.Selection.GlueRotation

@[expose] public section

/-! # A regular scalar equation at the centre of an equal-length star -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

open HeunSpectralTrees.Finite

variable {X Y : Fin (k+1) → ℂ} {γ δ : Fin (k+1) → ℝ → ℂ}
    {j l : Fin (k+1)}

open HeunSpectralTrees.LowRadial HeunSpectralTrees.LowContact.Motion

variable {d : Cycle γ}

variable {u : ℝ → ℂ} {W : ℂ}

theorem tip_power (hk : 0 < k) (L : ℝ) :
    sectorTip k L ^ k = -((axisLength k L:ℂ) ^ k) := by
  change ((axisLength k L:ℂ)*phase (π/k)) ^ k = _
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [mul_pow,← phase_nat_mul,mul_div_cancel₀ _ hk',phase_pi,mul_neg_one]

theorem axis_ratio_deriv (hk : 0 < k)
    (hf : RegularAxis X u W) (hs : s ∈ core)
    (hq : rootPolynomial X = Polynomial.X^(k+1) - C a) :
    HasDerivAt (fun r ↦ u r / deriv u r)
      ((((k:ℂ)+1)/k) * (1 - W^k * (u s/deriv u s)^k)) s := by
  have hu := (hf.reg _ hs).differentiableAt.hasDerivAt
  have hv := (hf.reg _ hs).deriv.differentiableAt.hasDerivAt
  have hx := hf.ne_zero hs
  have hy := hf.nz s hs
  have h₁ := hu.mul (hv.fun_pow k)
  have h₂ := ((hu.fun_pow (k+1)).sub_const a).const_mul (W^k)
  have he := h₁.unique (h₂.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    rw [Pi.mul_apply,hf.identity t ht,hq,eval_sub,eval_pow,eval_X,eval_C]))
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,← mul_assoc (W^k)] at he
  have h := hu.fun_div hv hy
  rw [ratio_deriv_formula hk hx hy he] at h
  convert h using 1
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [mul_div_mul_left _ _ hx,div_pow]
  field_simp
  ring

end HeunSpectralTrees.Selection
