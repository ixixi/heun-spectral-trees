module

public import HeunSpectralTrees.Geometry.FreeCone
public import HeunSpectralTrees.Geometry.InnerChart
public import HeunSpectralTrees.Geometry.InnerArguments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cone coordinates on geodesics with free phase -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {b c d : ℂ} {τ : ℝ} {R : ℂ × ℂ → ℂ}

theorem inner_chart_profile (hk : 0 < k) (hτ : 0 < τ) (hc : c ≠ 0)
    (hu : Tendsto γ (𝓝[>] 0) (𝓝 1)) (hd : (∀ s ∈ Ioo 0 τ, DifferentiableAt ℝ γ s ∧ DifferentiableAt ℝ (deriv γ) s ∧
      ((γ s-1) / innerPolynomial m P ξ b (γ s)) * deriv γ s ^ k = c))
    (hR : AnalyticAt ℂ R (b,1)) (hn : R (b,1) ≠ 0)
    (he : ∀ s ∈ Ioo 0 τ, AnalyticAt ℂ (innerChart R) (b,γ s) ∧
      (coneExponent k:ℂ)^k * innerChart R (b,γ s) *
        deriv (fun z => innerChart R (b,z)) (γ s) ^ k =
          (γ s-1) / innerPolynomial m P ξ b (γ s))
    (hdir : Tendsto (fun s => unitDirection (γ s-1)) (𝓝[>] 0) (𝓝 d)) :
    ∀ s ∈ Ioo 0 τ, innerChart R (b,γ s) ^ (k+1) = c * (s:ℂ)^k ∧
      unitDirection (innerChart R (b,γ s)) = d * unitDirection (R (b,1)) := by
  let U := fun z => innerChart R (b,z)
  have hd' (x : ℝ) (hx : x ∈ Ioo 0 τ) : HasDerivAt (U ∘ γ) (deriv U (γ x) * deriv γ x) x :=
    (analytic_at_slice (he x hx).1).differentiableAt.hasDerivAt.comp x (hd x hx).1.hasDerivAt
  have hlim : Tendsto (U ∘ γ) (𝓝[>] 0) (𝓝 0) := by
    have h₁ := (hu.sub_const 1).mul (hR.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := b)).prodMk_nhds hu))
    rw [sub_self,zero_mul] at h₁
    exact h₁
  have hp (s : ℝ) (hs : s ∈ Ioo 0 τ) : (U ∘ γ) s ^ (k+1) = c * (s:ℂ)^k := by
    refine model_free_power hk hτ hc hlim ?_ ?_ hs
    · intro r hr
      refine ⟨(hd' r hr).differentiableAt,?_⟩
      have h₁ : DifferentiableAt ℝ (fun x => deriv U (γ x)) r :=
        ((analytic_at_slice (he r hr).1).deriv.differentiableAt.hasDerivAt.comp r
          (hd r hr).1.hasDerivAt).differentiableAt
      apply (h₁.mul (hd r hr).2.1).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
      exact (hd' x hx).deriv
    · intro r hr
      rw [(hd' r hr).deriv,Function.comp_apply,mul_pow,← mul_assoc]
      unfold U
      rw [(he r hr).2,(hd r hr).2.2]
  intro s hs
  refine ⟨hp s hs,?_⟩
  have hh := hdir.mul (unitDirection_tendsto (hR.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := b)).prodMk_nhds hu)) hn)
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hh
  filter_upwards [Ioo_mem_nhdsGT hτ] with r hr
  rw [Function.comp_apply,← unitDirection_mul]
  exact model_direction (fun t ht => (hd' t ht).continuousAt.continuousWithinAt) hp hs hr

end HeunSpectralTrees.Geometry
