module

public import HeunSpectralTrees.Selection.BarrierDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two lower bounds for each denominator along a separated radial segment
-/

@[expose] public section

open Polynomial Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {d z : ℂ} {r c : ℝ}

theorem radial_norm (hd : ‖d‖ = 1) (hr : 0 ≤ r) : ‖(r:ℂ)*d‖ = r := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,hd,mul_one]

theorem radial_factor (hd : ‖d‖ = 1) (hr : 0 ≤ r)
    (hc : 2*c ≤ ‖d - unitDirection z‖) :
    c*r ≤ ‖(r:ℂ)*d-z‖ ∧ c*‖z‖ ≤ ‖(r:ℂ)*d-z‖ := by
  have hu : (‖z‖:ℂ) * unitDirection z = z := by
    by_cases hz : z = 0
    · simp [hz]
    rw [unitDirection,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
  have hb := abs_norm_sub_norm_le ((r:ℂ)*d) z
  rw [radial_norm hd hr] at hb
  have hn : ‖unitDirection z‖ ≤ 1 := by
    by_cases hz : z = 0
    · simp [unitDirection,hz]
    exact (direction_norm_one hz).le
  constructor
  · have he : (r:ℂ) * (d - unitDirection z) =
        ((r:ℂ)*d-z) + ((‖z‖:ℂ)-r)*unitDirection z := by
      rw [sub_mul,hu]
      ring
    have h := norm_add_le ((r:ℂ)*d-z) (((‖z‖:ℂ)-r)*unitDirection z)
    rw [← he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
      norm_mul ((‖z‖:ℂ)-r),← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] at h
    have h' := mul_le_of_le_one_right (abs_nonneg (r-‖z‖)) hn
    linarith [mul_le_mul_of_nonneg_left hc hr]
  · have he : (‖z‖:ℂ) * (d - unitDirection z) =
        ((r:ℂ)*d-z) + ((‖z‖:ℂ)-r)*d := by
      rw [mul_sub,hu]
      ring
    have h := norm_add_le ((r:ℂ)*d-z) (((‖z‖:ℂ)-r)*d)
    rw [← he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      norm_mul ((‖z‖:ℂ)-r),← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,hd,mul_one,
      abs_sub_comm] at h
    linarith [mul_le_mul_of_nonneg_left hc (norm_nonneg z)]

theorem radial_product {k : ℕ} {ξ : Fin (k+1) → ℂ} (hd : ‖d‖ = 1)
    (hr : 0 ≤ r) (hc : 0 < c) (hsep : ∀ j, 2*c ≤ ‖d - unitDirection (ξ j)‖)
    (hξ : ∃ j, ‖ξ j‖ = 1) :
    c^(k+1)*r^k ≤ ‖(rootPolynomial ξ).eval ((r:ℂ)*d)‖ := by
  classical
  obtain ⟨j,hj⟩ := hξ
  rw [eval_rootPolynomial,norm_prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have h := (radial_factor hd hr (hsep j)).2
  rw [hj,mul_one] at h
  have h' : ∏ _i ∈ Finset.univ.erase j, (c*r) ≤
      ∏ i ∈ Finset.univ.erase j, ‖(r:ℂ)*d-ξ i‖ :=
    Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg hc.le hr)
      (fun i _ ↦ (radial_factor hd hr (hsep i)).1)
  rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,
    Fintype.card_fin,Nat.add_sub_cancel,mul_pow] at h'
  rw [pow_succ',mul_assoc]
  exact mul_le_mul h h' (by positivity) (norm_nonneg _)

end HeunSpectralTrees.Selection
