module

public import HeunSpectralTrees.Geometry.BranchRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite first order remainders for the logarithmic expansion -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {θ ρ r s B a : ℝ} {V R : AnnularPair → ℂ} {A D C : ℂ → ℂ}
    {b L v : ℂ}


def logLeading (k m : ℕ) (P : Polynomial ℂ) (ξ : ℂ) (θ : ℝ) (b : ℂ) : ℂ :=
  branchScale k m P ξ θ / k * Real.log (1/‖b‖)

theorem log_ray_zero
    (hb : Tendsto u l (𝓝[≠] 0))
    (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase θ))) :
    Tendsto (fun i => u i * rayLog θ (u i)) l (𝓝 0) := by
  have h := (rayLog_weighted_limit zero_lt_one hb hv).2
  apply h.congr'
  filter_upwards [hb.eventually self_mem_nhdsWithin] with i hi
  rw [Complex.ofReal_one,one_mul,exp_rayLog θ hi]

theorem log_coefficient_limit (hC : AnalyticAt ℂ C 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase θ))) :
    Tendsto (fun i => rayLog θ (u i)*C (u i) + (Real.log (1/‖u i‖):ℂ)*C 0)
      l (𝓝 ((θ:ℂ)*Complex.I*C 0)) := by
  have h₁ := ((Complex.continuous_ofReal.tendsto _).comp (rayArg_limit hv)).mul_const Complex.I
  have h₂ := (log_ray_zero hb hv).mul (analytic_dslope_limit hC hb)
  have h₃ := h₂.add (h₁.mul_const (C 0))
  rw [zero_mul,zero_add] at h₃
  have hn : ∀ᶠ i in l, u i ≠ 0 := hb.eventually self_mem_nhdsWithin
  apply h₃.congr'
  filter_upwards [rayLog_limit hn hv,hn] with i hi hi'
  rw [one_div,Real.log_inv,Complex.ofReal_neg,mul_right_comm (u i),complex_dslope hi',hi.1]
  simp only [Function.comp_apply]
  ring

theorem RootExpansion.log_deviation
    (hx : RootExpansion k m P ξ V R ρ r D C) (hA : AnalyticAt ℂ A 0)
    (hk : 0 < k) (hp : P.eval ξ ≠ 0) (hα : collisionExponent k m = 1)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase (θ-a)))) :
    let f := rootBranch k m P ξ θ a A D C
    let g := logLeading k m P ξ θ
    let d := branchScale k m P ξ θ
    let E := deriv A 0 - d * (D 0 - (↑(θ-a):ℂ)*Complex.I*C 0)
    Tendsto (fun i => (f (u i) - A 0)/u i - g (u i)) l (𝓝 E) ∧
    Tendsto (fun i => deriv f (u i) - g (u i)) l (𝓝 (E+d*C 0)) := by
  have h := tendsto_nhds_of_tendsto_nhdsWithin hb
  have hn : ∀ᶠ i in l, u i ≠ 0 := hb.eventually self_mem_nhdsWithin
  have hC := hx.defect.logarithmic hα
  rw [collisionUnit_zero k hp] at hC
  have h₀ := analytic_dslope_limit hA hb
  have h₁ := (hA.deriv.continuousAt.tendsto.comp h)
  have h₂ := (hx.defect.analytic.continuousAt.tendsto.comp h)
  have h₃ := (hx.defect.analyticResidual.continuousAt.tendsto.comp h)
  have h₄ := h.mul (hx.defect.analytic.deriv.continuousAt.tendsto.comp h)
  have h₅ := (log_ray_zero hb hv).mul (hx.defect.analyticResidual.deriv.continuousAt.tendsto.comp h)
  have h₆ := log_coefficient_limit hx.defect.analyticResidual hb hv
  have h₇ := (h₂.sub h₆).const_mul (branchScale k m P ξ θ)
  have hk₀ : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  dsimp only
  constructor
  · apply (h₀.sub h₇).congr'
    filter_upwards [hn] with i hi
    simp only [Function.comp_apply,rootBranch,rootValue,hα,Complex.ofReal_one,one_mul,
      exp_rayLog _ hi,logLeading,hC]
    rw [show A (u i) = u i*dslope A 0 (u i) + A 0 from
      sub_eq_iff_eq_add.mp (complex_dslope hi).symm]
    rw [show - (1:ℂ) / k = -(k:ℂ)⁻¹ by ring]
    field_simp
    ring

  · have hh := (h₁.sub h₇).add (((h₃.add h₅).sub h₄).const_mul (branchScale k m P ξ θ))
    simp only [zero_mul,add_zero,sub_zero] at hh
    apply hh.congr'
    filter_upwards [hn,hx.branch_analytic hA hb hv] with i hi h₈
    simp only [Function.comp_apply,h₈.2,branchRate,hα,Complex.ofReal_one,one_mul,
      exp_rayLog _ hi,logLeading,hC]
    field_simp
    ring

end HeunSpectralTrees.Geometry
