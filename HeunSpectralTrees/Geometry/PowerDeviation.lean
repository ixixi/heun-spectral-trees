module

public import HeunSpectralTrees.Geometry.BranchRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # First order remainder for the power law at a multiple root -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {θ ρ r s B a : ℝ} {V R : AnnularPair → ℂ} {A D C : ℂ → ℂ}
    {b L v : ℂ}


def radialTerm (k m : ℕ) (P : Polynomial ℂ) (ξ : ℂ) (θ a : ℝ) (b : ℂ) : ℂ :=
  (collisionScale k m P ξ b:ℂ) * phase (collisionExponent k m * (rayArg (θ-a) b - θ)) *
    (innerConstant k m:ℂ)

/-- Errors in both the value and its angular derivative, divided by the
complex displacement, have the same finite limit. -/
theorem RootExpansion.power_deviation
    (hx : RootExpansion k m P ξ V R ρ r D C) (hA : AnalyticAt ℂ A 0)
    (hk : 0 < k) (hm : m < k) (hp : P.eval ξ ≠ 0) (hα : collisionExponent k m < 1)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase (θ-a)))) :
    let f := rootBranch k m P ξ θ a A D C
    let g := radialTerm k m P ξ θ a
    Tendsto (fun i => (f (u i) - A 0 - g (u i)) / u i) l (𝓝 (deriv A 0)) ∧
    Tendsto (fun i => (u i * deriv f (u i) - collisionExponent k m * g (u i)) / u i)
      l (𝓝 (deriv A 0)) := by
  have h := tendsto_nhds_of_tendsto_nhdsWithin hb
  have hn : ∀ᶠ i in l, u i ≠ 0 := hb.eventually self_mem_nhdsWithin
  obtain ⟨hD,hC⟩ := hx.defect.power hα
  rw [collisionUnit_zero k hp,neg_one_mul] at hD
  have hC' : C = fun _ => 0 := funext hC
  subst C
  have h₀ := analytic_dslope_limit hA hb
  have h₁ := analytic_dslope_limit hx.defect.analytic hb
  have h₂ := (hA.deriv.continuousAt.tendsto.comp h)
  have h₃ := (hx.defect.analytic.deriv.continuousAt.tendsto.comp h)
  have h₄ := (rayLog_weighted_limit (collisionExponent_pos hk hm) hb hv).1.const_mul
    (branchScale k m P ξ θ)
  rw [mul_zero] at h₄
  have h₅ : ∀ᶠ i in l, radialTerm k m P ξ θ a (u i) =
      branchScale k m P ξ θ * Complex.exp ((collisionExponent k m:ℂ)*rayLog (θ-a) (u i)) *
        (innerConstant k m:ℂ) := by
    filter_upwards [rayLog_limit hn hv,hn] with i hi hi'
    rw [branchScale_polar k m P ξ hi' hi.1,radialTerm]

  dsimp only
  constructor
  · have hh := h₀.sub (h₄.mul h₁)
    rw [zero_mul,sub_zero] at hh
    apply hh.congr'
    filter_upwards [hn,h₅] with i hi hr
    rw [eq_div_iff hi,hr,rootBranch,rootValue]
    linear_combination complex_dslope (g := A) hi -
      (branchScale k m P ξ θ * Complex.exp ((collisionExponent k m:ℂ)*rayLog (θ-a) (u i))) *
        (complex_dslope (g := D) hi - hD)
  · have hh := h₂.sub (h₄.mul ((h₁.const_mul (collisionExponent k m:ℂ)).add h₃))
    rw [zero_mul,sub_zero] at hh
    apply hh.congr'
    filter_upwards [hn,h₅,hx.branch_analytic hA hb hv] with i hi hr hrate
    simp only [Function.comp_apply,eq_div_iff hi,hr,hrate.2,branchRate,deriv_const',
      mul_zero,sub_zero]
    have hd := complex_dslope (g := D) hi
    rw [hD] at hd
    rw [show D (u i) = u i * dslope D 0 (u i) + -(innerConstant k m:ℂ) from
      sub_eq_iff_eq_add.mp hd.symm]
    field_simp
    ring

end HeunSpectralTrees.Geometry
