module

public import HeunSpectralTrees.Finite.HighProjection

@[expose] public section

/-! # First-mode and mean-mode estimates with the explicit constants -/

namespace HeunSpectralTrees.Finite.High.Modes

open Real Spatial

noncomputable section

private theorem two_term {a b c d σ A E : ℝ}
    (hσ : 0 ≤ σ) (hb : b^2 ≤ A+E/2) (hd : d^2 = E)
    (hv : c^2 ≤ 4/3*σ^2-13/6*a^2) :
    a*b+c*d ≤ σ*√(8/13*A+64/39*E) := by
  have hs : 0 ≤ E := hd ▸ sq_nonneg _
  have hA : 0 ≤ A+E/2 := (sq_nonneg b).trans hb
  have hm : 0 ≤ 8/13*A+64/39*E := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hm]
  calc
    _ ≤ (13/6*a^2+c^2)*(6/13*b^2+d^2) := by
      linear_combination 1/78 * sq_nonneg (13*a*d-6*b*c)
    _ ≤ (4/3*σ^2)*(6/13*(A+E/2)+E) := by
      rw [hd]
      exact mul_le_mul (by linarith only [hv]) (by linarith only [hb])
        (by positivity) (by positivity)
    _ = _ := by ring

theorem mean_term {c v : ℤ → ℂ} {A E V σ : ℝ} {z : ℂ}
    (ha : HasSum (area c) A) (he : HasSum (fourierEnergy c) E)
    (hs : ∀ n, ‖v (-n)‖ = ‖v n‖) (hv : HasSum (variation v) V)
    (hσ : 0 ≤ σ) (hV : V ≤ σ^2)
    (hz : HasSum (interaction c v 0) z) :
    ‖z‖ ≤ σ*√(8/13*A+64/39*E) := by
  obtain ⟨T,ht,ht'⟩ := zero_sum hs hv
  have htn : 0 ≤ T := by rw [← ht.tsum_eq]; exact tsum_nonneg (dual_nonneg v 0)
  have hen : 0 ≤ E := by rw [← he.tsum_eq]; exact tsum_nonneg (energy_nonneg c)
  have hnorm : ‖interaction c v 0 1‖ = ‖v 1‖*‖c 1‖ := by
    simp [interaction,hs]
  calc
    ‖z‖ ≤ ‖interaction c v 0 1‖+‖z-interaction c v 0 1‖ := by
      simpa using norm_add_le (interaction c v 0 1) (z-interaction c v 0 1)
    _ ≤ ‖v 1‖*‖c 1‖+√T*√E := by rw [hnorm]; exact add_le_add_right (projection hz he ht) _
    _ ≤ _ := two_term hσ (mode_sq ha he) (Real.sq_sqrt hen)
      (by rw [Real.sq_sqrt htn]; linarith only [ht',hV])

theorem first_term {c v : ℤ → ℂ} {E V σ : ℝ} {z : ℂ}
    (he : HasSum (fourierEnergy c) E)
    (hs : ∀ n, ‖v (-n)‖ = ‖v n‖) (hv : HasSum (variation v) V)
    (hσ : 0 ≤ σ) (hV : V ≤ σ^2)
    (hz : HasSum (interaction c v 1) z) :
    ‖z-(-Complex.I*v 0*c 1)‖ ≤ σ*√E := by
  simpa only [interaction,Int.cast_one,mul_one,sub_self] using
    (projection hz he (first_sum hs hv)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hσ,hV⟩) (Real.sqrt_nonneg _))

end
end HeunSpectralTrees.Finite.High.Modes
