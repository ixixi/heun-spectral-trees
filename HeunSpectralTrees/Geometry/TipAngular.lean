module

public import HeunSpectralTrees.Geometry.TipWinner
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Angular monotonicity on a small sector -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open Planar
open scoped Real
variable {d : ℕ} {Γ : Fin d ≃ LocalRay k Q ξ} {α β : ℕ → ℝ} {v : ℂ} {a : ℝ}

open Selection
variable {f g : ℂ → ℂ} {b : ℂ}

def tipLevel (f g : ℂ → ℂ) (r θ τ : ℝ) :=
  (f ((r:ℂ)*phase (θ+τ)) - g ((r:ℂ)*phase (θ+τ))).re

theorem TipPairAt.angular {r θ τ : ℝ} (h : TipPairAt k Q ξ f g ((r:ℂ)*phase (θ+τ))) :
    ∃ c > 0, HasDerivAt (tipLevel f g r θ) c τ := by
  let z := fun t : ℂ => (r:ℂ)*Complex.exp (((θ:ℂ)+t)*Complex.I)
  have hz : ∀ t : ℝ, z (t:ℂ) = (r:ℂ)*phase (θ+t) := fun t => by simp only [z,phase,Complex.ofReal_add]
  rw [← hz] at h
  have hd : HasDerivAt z (z τ * Complex.I) (τ:ℂ) := by
    have hd' := ((((hasDerivAt_id' (τ:ℂ)).const_add (θ:ℂ)).mul_const
      Complex.I).cexp.const_mul (r:ℂ))
    simpa only [z,one_mul,mul_assoc] using! hd'
  have he := ((h.analytic_first.differentiableAt.hasDerivAt.sub
    h.analytic_second.differentiableAt.hasDerivAt).comp (τ:ℂ) hd).real_of_complex
  refine ⟨_,?_,he.congr_of_eventuallyEq ?_⟩
  · rw [← mul_assoc,mul_comm _ (z _),Complex.mul_I_re]
    exact neg_pos.mpr h.transverse
  · filter_upwards with t
    simp only [Function.comp_apply,hz,Pi.sub_apply,tipLevel]

theorem angular_mono {r θ ε : ℝ}
    (h : ∀ τ ∈ Ioo (-ε) ε, TipPairAt k Q ξ f g ((r:ℂ)*phase (θ+τ))) :
    StrictMonoOn (tipLevel f g r θ) (Ioo (-ε) ε) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro τ hτ
    obtain ⟨c,_,hc⟩ := (h _ hτ).angular
    exact hc.continuousAt.continuousWithinAt
  · intro τ hτ
    obtain ⟨c,hc,hd⟩ := (h _ (interior_subset hτ)).angular
    rwa [hd.deriv]

end HeunSpectralTrees.Geometry
