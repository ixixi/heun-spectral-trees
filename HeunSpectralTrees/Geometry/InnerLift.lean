module

public import HeunSpectralTrees.Geometry.AnnularGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Development from the rescaled starting tip -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ z b : ℂ} {γ : ℝ → ℂ}
    {θ α ρ r s : ℝ} {V R : AnnularPair → ℂ} {ι : Type*} {l : Filter ι} {u : ι → ℂ}


variable {L : ℂ} {F : ℂ → ℂ} {K : ℝ}

def innerLift (k m : ℕ) (P : Polynomial ℂ) (ξ : ℂ) (θ : ℝ)
    (b L : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  branchScale k m P ξ θ * (Complex.exp ((collisionExponent k m:ℂ)*L) * F ((z-ξ)/b))

theorem innerLift_power (hk : 0 < k) (hn : m+n=k+1) (hp : P.eval ξ ≠ 0)
    (h : Q = (X-C ξ)^m * P) (hd : phase θ ^ n = unitDirection (P.eval ξ))
    (hL : Complex.exp L = b)
    (hF : ∀ w ∈ innerPatch K, HasDerivAt F (perturbedForm k m (collisionUnit k P ξ) b w) w)
    (hz : (z-ξ)/b ∈ innerPatch K) :
    AnalyticAt ℂ (innerLift k m P ξ θ b L F) z ∧
      deriv (innerLift k m P ξ θ b L F) z ^ k = (z-(ξ+b))/Q.eval z := by
  have hb := hL.symm.trans_ne (Complex.exp_ne_zero _)
  have h₁ := Complex.slitPlane_ne_zero (innerSlit_sub hz.1)
  have h₂ : z-ξ ≠ 0 := fun he => h₁ (by rw [he,zero_div])
  have ha : AnalyticAt ℂ F ((z-ξ)/b) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [(open_innerSlit.inter isOpen_ball).mem_nhds hz] with w hw
    exact (hF w hw).differentiableAt
  constructor
  · exact analyticAt_const.mul (analyticAt_const.mul
      (ha.comp (f := fun z => (z-ξ)/b) ((analyticAt_id.sub analyticAt_const).div analyticAt_const hb)))
  have hd' := ((((hF _ hz).comp z (((hasDerivAt_id' z).sub_const ξ).div_const b)).const_mul
      (Complex.exp ((collisionExponent k m:ℂ)*L))).const_mul
      (branchScale k m P ξ θ)).deriv

  change deriv (innerLift k m P ξ θ b L F) z = _ at hd'
  rw [hd',mul_pow,branchScale_pow hk hp hn hd,mul_pow,collision_exponential_pow hk hn hL,
    mul_pow,perturbedForm,mul_pow,innerForm_power hk m h₁,collisionUnit_pow hk,
    mul_div_cancel₀ _ hb,add_sub_cancel,h,eval_mul,eval_pow,eval_X,
    eval_pow,eval_sub,eval_X,eval_C,div_pow,div_pow,one_pow]
  by_cases he : P.eval z = 0
  · simp [he]
  have he' : b^n * b^m = b^k*b := by rw [← pow_add,Nat.add_comm,hn,pow_succ]
  field_simp
  linear_combination (z-ξ-b)*he'

end HeunSpectralTrees.Geometry
