module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform control of complex Picard iterates on a disk -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Metric Filter Set
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {c a : ℂ} {r K : ℝ} {f : ℂ → E → E}

theorem picard_approximants (a : ℂ) (y : E)
    (h : ∀ g : ℂ → E, DifferentiableOn ℂ g (ball c r) →
      DifferentiableOn ℂ (fun z => f z (g z)) (ball c r)) :
    ∃ u : ℕ → ℂ → E, u 0 = (fun _ => y) ∧ (∀ n, u n a = y) ∧
      ∀ n, ∀ z ∈ ball c r, HasDerivAt (u (n+1)) (f z (u n z)) z := by
  let V := {g : ℂ → E // DifferentiableOn ℂ g (ball c r)}
  have aux (g : V) : ∃ v : V, v.val a = y ∧ ∀ z ∈ ball c r, HasDerivAt v.val (f z (g.val z)) z := by
    obtain ⟨v,hv,hd⟩ := (h _ g.property).isExactOn_ball.with_val_at a y
    exact ⟨⟨v,fun z hz => (hd z hz).differentiableAt.differentiableWithinAt⟩,hv,hd⟩
  choose S hS hd using aux
  let g₀ : V := ⟨fun _ => y,differentiableOn_const _⟩
  refine ⟨fun n => (S^[n] g₀).val,rfl,?_,?_⟩
  · rintro (_|n)
    · exact rfl
    dsimp only
    rw [Function.iterate_succ_apply']
    exact hS _
  intro n
  dsimp only
  rw [Function.iterate_succ_apply']
  exact hd _

omit [CompleteSpace E] in
theorem picard_bounds (ha : a ∈ ball c r) (hK : 1 ≤ K)
    (hsmall : 2*r*K ≤ 1/2)
    (hb : ∀ z ∈ ball c r, ‖f z 0‖ ≤ K)
    (hl : ∀ z ∈ ball c r, ∀ x y, ‖f z x - f z y‖ ≤ K*‖x-y‖)
    {y : E} {u : ℕ → ℂ → E}
    (h₀ : u 0 = (fun _ => y)) (hi : ∀ n, u n a = y)
    (hu : ∀ n, ∀ z ∈ ball c r, HasDerivAt (u (n+1)) (f z (u n z)) z) :
    ∀ n, ∀ z ∈ ball c r, ‖u (n+1) z - u n z‖ ≤ (1+‖y‖)*(1/2:ℝ)^(n+1) := by
  have hk : 0 ≤ K := by linarith
  have hd (z : ℂ) (hz : z ∈ ball c r) : ‖z-a‖ ≤ 2*r := by
    rw [← dist_eq_norm,two_mul]
    exact (dist_triangle z c a).trans (add_le_add (le_of_lt hz)
      (by rw [dist_comm]; exact le_of_lt ha))
  have hh (n : ℕ) (v : ℂ → E)
      (hv : ∀ z ∈ ball c r, HasDerivAt (fun x => u (n+1) x - u n x) (v z) z)
      (hb' : ∀ z ∈ ball c r, ‖v z‖ ≤ K * ((1+‖y‖)*(1/2:ℝ)^n)) :
      ∀ z ∈ ball c r, ‖u (n+1) z - u n z‖ ≤ (1+‖y‖)*(1/2:ℝ)^(n+1) := by
    intro z hz
    have he := (convex_ball c r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hv w hw).hasDerivWithinAt) hb' ha hz
    rw [hi,hi,sub_self,sub_zero] at he
    refine he.trans ((mul_le_mul_of_nonneg_left (hd _ hz) (by positivity)).trans ?_)
    rw [pow_succ,← mul_assoc (1+‖y‖)]
    convert mul_le_mul_of_nonneg_left hsmall
      (show 0 ≤ (1+‖y‖)*(1/2:ℝ)^n by positivity) using 1
    ring
  intro n
  induction n with
  | zero =>
    apply hh 0 (fun z => f z y)
    · intro z hz
      have h₁ := hu 0 z hz
      rw [h₀] at h₁ ⊢
      simpa only [sub_zero] using h₁.fun_sub (hasDerivAt_const z y)
    · intro z hz
      have h₁ := hl z hz y 0
      rw [sub_zero] at h₁
      rw [pow_zero,mul_one,mul_add,mul_one,add_comm K]
      exact (norm_le_norm_sub_add (f z y) (f z 0)).trans (add_le_add h₁ (hb z hz))
  | succ n ih =>
    apply hh (n+1) (fun z => f z (u (n+1) z) - f z (u n z))
    · exact fun z hz => (hu (n+1) z hz).fun_sub (hu n z hz)
    · exact fun z hz => (hl z hz _ _).trans (mul_le_mul_of_nonneg_left (ih _ hz) hk)

end HeunSpectralTrees.Periods
