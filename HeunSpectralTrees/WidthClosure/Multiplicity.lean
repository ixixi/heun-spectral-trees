module

public import HeunSpectralTrees.WidthClosure.Growth
import Mathlib.Tactic.Linarith

/-! # One exceptional label, and uniform bounds on moving root lists -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection
open scoped Classical

variable {k : ℕ} {Y : Fin (k+1) → ℂ} {z : ℂ}
  {X : ℕ → Fin (k+1) → ℂ} {ρ : ℝ}

theorem one_exception (h : k ≤ (rootPolynomial Y).rootMultiplicity z) :
    ∃ j, ∀ i, i ≠ j → Y i = z := by
  rw [multiplicity_rootPolynomial] at h
  let s := Finset.univ.filter fun i => z = Y i
  have ht : (sᶜ).card ≤ 1 := by
    rw [Finset.card_compl,Fintype.card_fin]
    change k ≤ s.card at h
    omega
  by_cases he : ∃ i, Y i ≠ z
  · obtain ⟨j,hj⟩ := he
    refine ⟨j,fun i hi => ?_⟩
    by_contra h'
    exact hi (Finset.card_le_one.mp ht i (by simp [s,Ne.symm h']) j (by simp [s,Ne.symm hj]))
  push Not at he
  exact ⟨0,fun i _ => he i⟩

theorem near_roots (hY : Tendsto X atTop (𝓝 Y)) (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∀ i, ‖X n i - Y i‖ < ρ := by
  rw [eventually_all]
  intro i
  simpa [Metric.mem_ball,dist_eq_norm] using (tendsto_pi_nhds.mp hY i).eventually
    (Metric.ball_mem_nhds (Y i) hρ)

theorem bounded_roots (hY : Tendsto X atTop (𝓝 Y)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ∀ i, ‖X n i‖ ≤ M := by
  refine ⟨‖Y‖+1,by positivity,?_⟩
  filter_upwards [hY.norm.eventually (gt_mem_nhds (lt_add_one ‖Y‖))] with n hn i
  exact (norm_le_pi_norm (X n) i).trans hn.le

end HeunSpectralTrees.WidthClosure
