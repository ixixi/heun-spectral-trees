module

public import HeunSpectralTrees.Main.BranchBound
public import HeunSpectralTrees.Main.UniformRatio
import Mathlib.Tactic.Linarith

/-! # Control of all branches in a prescribed root disk -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator
open Filter Topology Metric Bornology Polynomial

variable {k : ℕ} {B : ℝ}

theorem uniform_branch (k : ℕ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in cobounded ℂ,
      ∀ A : Operator k, A.rootsBounded B → ∀ w : ℂ, ‖w‖ ≤ 4 →
      AnalyticAt ℂ A.branchValue (w/t) ∧ ‖A.branchValue (w/t) - 1‖ < 1/2 ∧
      ‖A.branchValue (w/t) - 1‖ ≤ C*(‖w‖/‖t‖) := by
  obtain ⟨r,C,hr,hC,h⟩ := marked_bound k (k+1) hB
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_cobounded_le_norm (5 / r),
    eventually_cobounded_le_norm (10*C),eventually_ne_cobounded 0] with t ht ht' ht₀
  intro A hb w hw
  have hp := norm_pos_iff.mpr ht₀
  have hu : ‖w/t‖ < r := by
    rw [norm_div,div_lt_iff₀ hp]
    linarith [(div_le_iff₀ hr).mp ht]
  have hh : AnalyticAt ℂ A.branchValue (w/t) ∧ ‖A.branchValue (w/t)-1‖ ≤ C*‖w/t‖ :=
    h (A.Q k).roots (by rw [IsAlgClosed.card_roots_eq_natDegree,A.degree_top]) hb _ hu
  rw [norm_div] at hh
  refine ⟨hh.1,hh.2.trans_lt ?_,hh.2⟩
  rw [← mul_div_assoc,div_lt_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_left hw hC.le]

end HeunSpectralTrees.Operator
