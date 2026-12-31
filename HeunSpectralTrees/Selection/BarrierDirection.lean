module

public import HeunSpectralTrees.Selection.SectorProjection
public import HeunSpectralTrees.Geometry.RadialAngles
import Mathlib.Tactic.Linarith

/-!
# A trial direction separated uniformly from any tuple of root directions
-/

@[expose] public section

open Polynomial Filter Topology Set
open scoped Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

theorem trial_direction (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ : Fin (k+1) → ℂ, ∃ d : ℂ, ‖d‖ = 1 ∧
      ∀ j, 2*c ≤ ‖d - unitDirection (ξ j)‖ := by
  let a := fun i : Fin (k+2) ↦ (((i.val:ℝ) + 1) * (2*π)) / (k+3:ℝ)
  let D := fun i ↦ phase (a i)
  have h (i : Fin (k+2)) : a i ∈ Ioo 0 (2*π) := by
    have hi : (i.val:ℝ) < (k+2:ℝ) := by exact_mod_cast i.isLt
    refine ⟨by unfold a; positivity,?_⟩
    rw [show a i = _ / (k+3:ℝ) from rfl,div_lt_iff₀ (by positivity),mul_comm (2*π)]
    exact mul_lt_mul_of_pos_right (by linarith) Real.two_pi_pos
  have hi : Function.Injective D := by
    intro i j hij
    have he := phase_inj_of_Ioo (h i) (h j) hij
    unfold a at he
    have hx := (div_left_inj' (show (k+3:ℝ) ≠ 0 by positivity)).mp he
    have hy := add_right_cancel (mul_right_cancel₀ Real.two_pi_pos.ne' hx)
    exact Fin.ext (by exact_mod_cast hy)
  have hs : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 4*c < ‖D i - D j‖ := by
    simp only [eventually_all]
    intro i j
    by_cases he : i = j
    · simp [he]
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne he))
    have hl : Tendsto (fun c : ℝ ↦ 4*c) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul (4:ℝ)
    exact fun _ ↦ hl.eventually (gt_mem_nhds hp)
  obtain ⟨c,hc,hc'⟩ := (hs.and self_mem_nhdsWithin).exists
  refine ⟨c,hc',fun ξ ↦ ?_⟩
  by_contra! hbad
  choose j hj using fun i ↦ hbad (D i) (phase_one _)
  have hj' : Function.Injective j := by
    intro i l he
    by_contra hne
    have hb := norm_sub_le_norm_sub_add_norm_sub (D i) (unitDirection (ξ (j l))) (D l)
    rw [norm_sub_rev (unitDirection (ξ (j l))) (D l)] at hb
    have ht := hj i
    rw [he] at ht
    linarith [hc i l hne,hj l]
  have hcard := Fintype.card_le_of_injective j hj'
  simp only [Fintype.card_fin] at hcard
  omega

end HeunSpectralTrees.Selection
