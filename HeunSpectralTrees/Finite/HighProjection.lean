module

public import HeunSpectralTrees.Finite.HighPairing

@[expose] public section

/-! # Weighted Cauchy--Schwarz for the two projected transport equations -/

namespace HeunSpectralTrees.Finite.High.Modes

open Real Filter Spatial

noncomputable section

theorem zero_sum {v : ℤ → ℂ} {V : ℝ} (hs : ∀ n, ‖v (-n)‖ = ‖v n‖)
    (hv : HasSum (variation v) V) :
    ∃ T, HasSum (dual v 0) T ∧ T ≤ 4/3*V - 13/6*‖v 1‖^2 := by
  have ha : HasSum (allotment v) (8/3*V-13/6*(‖v 1‖^2+‖v 1‖^2)) :=
    (hv.mul_left _).sub (((hasSum_ite_eq (1:ℤ) (‖v 1‖^2)).add
      (hasSum_ite_eq (-1:ℤ) (‖v 1‖^2))).mul_left _)
  have hm : Summable (dual v 0) := Summable.of_nonneg_of_le (dual_nonneg v 0)
    (fun n => (le_add_of_nonneg_right (dual_nonneg v 0 (-n))).trans
      (zero_pair v hs n)) ha.summable
  have hn : HasSum (fun n => dual v 0 (-n)) (∑' n, dual v 0 n) :=
    (Equiv.neg ℤ).hasSum_iff.mpr hm.hasSum
  refine ⟨_,hm.hasSum,?_⟩
  linarith only [hasSum_le (zero_pair v hs) (hm.hasSum.add hn) ha]

def interaction (c v : ℤ → ℂ) (j n : ℤ) := -Complex.I*(n:ℂ)*v (j-n)*c n
def remainder (c v : ℤ → ℂ) (j n : ℤ) := if n=1 then 0 else interaction c v j n

theorem remainder_sum {c v : ℤ → ℂ} {j : ℤ} {z : ℂ}
    (h : HasSum (interaction c v j) z) :
    HasSum (remainder c v j) (z-interaction c v j 1) := by
  refine (h.sub (hasSum_ite_eq (1:ℤ) (interaction c v j 1))).congr_fun fun n => ?_
  by_cases hn : n=1 <;> simp [hn,remainder]

theorem remainder_norm (c v : ℤ → ℂ) (j n : ℤ) :
    ‖remainder c v j n‖ = √(dual v j n)*√(fourierEnergy c n) := by
  rw [← Real.sqrt_mul (dual_nonneg v j n)]
  by_cases hn : n=1
  · subst n
    simp [remainder,fourierEnergy,penalty]
  have hn' : (n:ℝ) ≠ 1 := by exact_mod_cast hn
  have h : ‖remainder c v j n‖^2 = dual v j n * fourierEnergy c n := by
    simp only [remainder,ite_eq_right hn,interaction,norm_mul,norm_neg,Complex.norm_I,
      one_mul, Complex.norm_intCast, mul_pow, sq_abs, dual,weight,fourierEnergy,penalty]
    have := sub_ne_zero.mpr hn'
    field_simp
  rw [← h,Real.sqrt_sq (norm_nonneg _)]

theorem projection {c v : ℤ → ℂ} {j : ℤ} {z : ℂ} {E T : ℝ}
    (h : HasSum (interaction c v j) z) (he : HasSum (fourierEnergy c) E)
    (ht : HasSum (dual v j) T) :
    ‖z-interaction c v j 1‖ ≤ √T*√E := by
  have hz := remainder_sum h
  unfold HasSum at hz
  refine le_of_tendsto hz.norm (Eventually.of_forall fun s => ?_)
  refine (norm_sum_le _ _).trans ?_
  simp only [remainder_norm]
  refine (Real.sum_sqrt_mul_sqrt_le s (dual_nonneg v j) (energy_nonneg c)).trans ?_
  have h₁ := ht.summable.sum_le_tsum s (fun n _ => dual_nonneg v j n)
  have h₂ := he.summable.sum_le_tsum s (fun n _ => energy_nonneg c n)
  rw [ht.tsum_eq] at h₁
  rw [he.tsum_eq] at h₂
  exact mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂) (by positivity) (by positivity)

end
end HeunSpectralTrees.Finite.High.Modes
