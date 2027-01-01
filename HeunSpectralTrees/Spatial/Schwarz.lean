module

public import HeunSpectralTrees.Spatial.Dual

@[expose] public section

/-! # The estimate on arbitrary finite-energy Fourier data -/

namespace HeunSpectralTrees.Spatial

open Real Set Phase Filter

noncomputable section

def action (x y a b : ℝ) (c : ℤ → ℂ) (n : ℤ) :=
  if n=0 ∨ n=1 then 0 else c n * response x y a b n

def fourierEnergy (c : ℤ → ℂ) (n : ℤ) := penalty n * ‖c n‖^2

theorem energy_nonneg (c : ℤ → ℂ) (n : ℤ) : 0 ≤ fourierEnergy c n :=
  mul_nonneg (penalty_nonneg n) (sq_nonneg _)

theorem action_norm (x y a b : ℝ) (c : ℤ → ℂ) (n : ℤ) :
    ‖action x y a b c n‖ = √(dualTerm x y a b n)*√(fourierEnergy c n) := by
  by_cases hn : n=0 ∨ n=1
  · rcases hn with h|h <;> subst n <;> simp [action,fourierEnergy,penalty]
  rw [← Real.sqrt_mul (dual_nonneg _ _ _ _ _), action,ite_eq_right hn,norm_mul,dualTerm,fourierEnergy,
    ← mul_assoc,div_mul_cancel₀ _ (penalty_ne hn),mul_comm,← mul_pow,
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

theorem partial_bound {x y a b E : ℝ} {c : ℤ → ℂ}
    (hx : 0 < x) (hy : 0 < y) (hs : x+y ≤ 1) (hc : HasSum (fourierEnergy c) E)
    (s : Finset ℤ) :
    ∑ n ∈ s, ‖action x y a b c n‖ ≤ √(magnitude x y a b)*√E := by
  have hm := magnitude_sum a b hx hy hs
  simp only [action_norm]
  refine (Real.sum_sqrt_mul_sqrt_le s (dual_nonneg x y a b) (energy_nonneg c)).trans ?_
  have hd := hm.summable.sum_le_tsum s (fun n _ => dual_nonneg x y a b n)
  have he := hc.summable.sum_le_tsum s (fun n _ => energy_nonneg c n)
  rw [hm.tsum_eq] at hd
  rw [hc.tsum_eq] at he
  exact mul_le_mul (Real.sqrt_le_sqrt hd) (Real.sqrt_le_sqrt he) (by positivity) (by positivity)

theorem action_summable {x y : ℝ} (a b : ℝ) {E : ℝ} {c : ℤ → ℂ}
    (hx : 0 < x) (hy : 0 < y) (hs : x+y ≤ 1) (hc : HasSum (fourierEnergy c) E) :
    Summable (action x y a b c) :=
  Summable.of_norm (summable_of_sum_le (fun _ => norm_nonneg _)
    (partial_bound hx hy hs hc))

theorem action_bound {x y a b E : ℝ} {c : ℤ → ℂ} {z : ℂ}
    (hx : 0 < x) (hy : 0 < y) (hs : x+y ≤ 1)
    (hc : HasSum (fourierEnergy c) E) (hz : HasSum (action x y a b c) z) :
    ‖z‖ ≤ √(magnitude x y a b)*√E := by
  unfold HasSum at hz
  refine le_of_tendsto hz.norm (Eventually.of_forall fun s => ?_)
  exact (norm_sum_le _ _).trans (partial_bound hx hy hs hc s)

end
end HeunSpectralTrees.Spatial
