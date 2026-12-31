module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniqueness from one initial value anywhere in a small convex set -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Metric Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c a : ℂ} {r K : ℝ} {f : ℂ → E → E} {u v : ℂ → E} {U : Set ℂ}

theorem picard_unique (hU : Convex ℝ U) (hs : U ⊆ ball c r) (ha : a ∈ U) (hK : 1 ≤ K)
    (hsmall : 2*r*K ≤ 1/2)
    (hl : ∀ z ∈ ball c r, ∀ x y, ‖f z x - f z y‖ ≤ K*‖x-y‖)
    (hu : ∀ z ∈ U, HasDerivAt u (f z (u z)) z)
    (hv : ∀ z ∈ U, HasDerivAt v (f z (v z)) z)
    (h : u a = v a) : EqOn u v U := by
  intro z hz
  have hk : 0 ≤ K := by linarith
  have hi := hU.segment_subset ha hz
  have hd (x : ℂ) (hx : x ∈ segment ℝ a z) := (hu x (hi hx)).fun_sub (hv x (hi hx))
  have hc : ContinuousOn (fun x => ‖u x-v x‖) (segment ℝ a z) :=
    fun x hx => (hd x hx).continuousAt.norm.continuousWithinAt
  have hs' : IsCompact (segment ℝ a z) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨p,hp,hm⟩ := hs'.exists_isMaxOn ⟨a,left_mem_segment ℝ _ _⟩ hc
  have he := (convex_segment a z).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hd w hw).hasDerivWithinAt)
    (fun w hw => (hl w (hs (hi hw)) _ _).trans (mul_le_mul_of_nonneg_left (hm hw) hk))
    (left_mem_segment ℝ a z) hp
  rw [h,sub_self,sub_zero] at he
  have h₁ : ‖p-a‖ ≤ 2*r := by
    rw [← dist_eq_norm,two_mul]
    exact (dist_triangle p c a).trans (add_le_add (le_of_lt (hs (hi hp)))
      (by rw [dist_comm]; exact le_of_lt (hs ha)))
  have h₂ := he.trans (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hk (norm_nonneg _)))
  rw [mul_comm K, mul_assoc, mul_comm K] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left hsmall (norm_nonneg _))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hm (right_mem_segment ℝ _ _)).trans (by linarith)))

end HeunSpectralTrees.Periods
