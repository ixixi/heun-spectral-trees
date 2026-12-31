module

public import HeunSpectralTrees.Periods.Operator
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Two projections of the band equation

For the projection identities it is enough to work locally on the open path.
The end at which the small root vanishes is handled by the residue limit,
without division by that root.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods

open Polynomial Filter
open scoped Topology

variable {k : ℕ} {Q P : ℂ[X]} {t τ w : ℂ}

/-- Reciprocal coordinates on the two algebraic curves, as in (2.2). -/
theorem band_to_cover (hQ : Q.natDegree = k + 1) (hw : w ≠ 0)
    (he : t * w = 1 - τ ^ k * Q.reverse.eval w) :
    t = w⁻¹ - Q.eval w⁻¹ * (τ * w) ^ k ∧ w⁻¹ * (τ * w) = τ := by
  let _ : Invertible w⁻¹ := invertibleOfNonzero (inv_ne_zero hw)
  have hr := eval₂_reverse_mul_pow (RingHom.id ℂ) w⁻¹ Q
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id, hQ] at hr
  constructor
  · rw [← hr, mul_pow, pow_succ, inv_pow]
    field_simp
    linear_combination he
  · field_simp

/-- The logarithmic derivative of the chosen root gives the residue.
The implicit derivative equation forces simplicity wherever the root is nonzero. -/
theorem band_log_derivative {u : ℂ → ℂ} (hud : DifferentiableAt ℂ u t)
    (hu : u t ≠ 0) (he : ∀ᶠ s in 𝓝 t, s * u s = 1 - τ ^ k * P.eval (u s)) :
    t + τ ^ k * P.derivative.eval (u t) ≠ 0 ∧
    -deriv u t / u t = (t + τ ^ k * P.derivative.eval (u t))⁻¹ := by
  have h₁ := (hasDerivAt_id' t).fun_mul hud.hasDerivAt
  have h₂ := (((P.hasDerivAt (u t)).comp t hud.hasDerivAt).const_mul (τ ^ k)).const_sub 1
  have eq := h₁.unique (h₂.congr_of_eventuallyEq he)
  have h : (t + τ ^ k * P.derivative.eval (u t)) * deriv u t = -u t := by
    linear_combination eq
  have hn : t + τ ^ k * P.derivative.eval (u t) ≠ 0 := by
    intro hz
    rw [hz, zero_mul, eq_comm, neg_eq_zero] at h
    exact hu h
  refine ⟨hn, ?_⟩
  field_simp
  linear_combination -h

/-- Pullback of the differentiated relative differential along the band path.
Here s is the band variable and t stays fixed. -/
theorem band_pullback {u : ℂ → ℂ} (hk : 0 < k)
    (hud : DifferentiableAt ℂ u τ)
    (hu : u τ ≠ 0) (hz : (u τ)⁻¹ - t ≠ 0)
    (he : ∀ᶠ s in 𝓝 τ, t * u s = 1 - s ^ k * P.eval (u s)) :
    (k : ℂ)⁻¹ * ((τ * u τ) / ((u τ)⁻¹ - t)) *
      deriv (fun s => (u s)⁻¹) τ =
      (t + τ ^ k * P.derivative.eval (u τ))⁻¹ := by
  have h₁ := hud.hasDerivAt.const_mul t
  have h₂ := (((hasDerivAt_id' τ).fun_pow k).fun_mul
    ((P.hasDerivAt (u τ)).comp τ hud.hasDerivAt)).const_sub 1
  have eq := h₁.unique (h₂.congr_of_eventuallyEq he)
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hw : ((u τ)⁻¹ - t) * u τ = τ ^ k * P.eval (u τ) := by
    rw [sub_mul, inv_mul_cancel₀ hu, he.self_of_nhds]
    ring
  have hpow : τ ^ (k - 1) * τ = τ ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have h : (t + τ ^ k * P.derivative.eval (u τ)) * τ * deriv u τ =
      -(k : ℂ) * (((u τ)⁻¹ - t) * u τ) := by
    rw [hw]
    simp only [Function.comp_apply] at eq
    linear_combination τ * eq - (k : ℂ) * P.eval (u τ) * hpow
  have hn : t + τ ^ k * P.derivative.eval (u τ) ≠ 0 := by
    intro hd
    rw [hd, zero_mul, zero_mul] at h
    exact (mul_ne_zero (neg_ne_zero.mpr hk0) (mul_ne_zero hz hu)) h.symm
  have hs : deriv (fun s => (u s)⁻¹) τ = -deriv u τ / u τ ^ 2 :=
    (hud.hasDerivAt.inv hu).deriv
  rw [hs]
  generalize (u τ)⁻¹ - t = v at h hz ⊢
  field_simp
  linear_combination -h

/-- The residue formula has a continuous value at the endpoint u(1) = 0.
The all-zero numerator and denominator of the quotient defining Ψ are avoided. -/
theorem band_residue_end {u : ℂ → ℂ} (hu : Tendsto u (𝓝 1) (𝓝 0))
    (hn : t + P.derivative.eval 0 ≠ 0) (k : ℕ) :
    Tendsto (fun s => (t + s ^ k * P.derivative.eval (u s))⁻¹)
      (𝓝 1) (𝓝 (t + P.derivative.eval 0)⁻¹) := by
  have hp := (P.derivative.hasDerivAt 0).continuousAt.tendsto.comp hu
  have hs : Tendsto (fun s : ℂ => s ^ k) (𝓝 1) (𝓝 1) := by
    simpa using (tendsto_id (x := 𝓝 (1 : ℂ))).pow k
  have h : Tendsto (fun s => t + s ^ k * P.derivative.eval (u s))
      (𝓝 1) (𝓝 (t + P.derivative.eval 0)) := by
    simpa only [one_mul, Function.comp_def] using
      (tendsto_const_nhds (x := t)).add (hs.mul hp)
  exact h.inv₀ hn

end HeunSpectralTrees.Periods

