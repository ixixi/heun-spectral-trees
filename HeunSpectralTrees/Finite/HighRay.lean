module

public import HeunSpectralTrees.Finite.HighAtlas
public import HeunSpectralTrees.Selection.RankDecay

@[expose] public section

/-! # The strict orientation conclusion for the ray moments -/

namespace HeunSpectralTrees.Finite.High

open Set MeasureTheory
open scoped Real

noncomputable section

variable {k : ℕ} {r : Radii k} {F : Fin (k+1) → ℂ → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}
    {t a : ℂ}

theorem stripSeams_eq_moments
    (he : ∀ j, ∀ s > 0, r.pullback F j s 0 = 1/(Γ j s-t)) :
    stripSeams r F = fun i => Selection.rayMoment (Γ i) t := by
  funext i
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun s hs => he i s hs

theorem strict_moments_of_atlas {q : Fin 6} (hq : (constants q).HasOrder k)
    (hv : Verified q (constants q).initial) (h : Atlas r F a)
    (he : ∀ j, ∀ s > 0, r.pullback F j s 0 = 1/(Γ j s-t)) :
    StrictPolygon (fun i => Selection.rayMoment (Γ i) t) := by
  have hk := r.hk
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < π/k by positivity)
    (div_lt_self Real.pi_pos hk')
  let b : ℂ := -2*Complex.I*(↑(Real.sin (π/k)) : ℂ)
  have hb : b ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hs.ne')
  let I := fun j => (stripSeams r F (j+1)-stripSeams r F j)/b
  rw [← stripSeams_eq_moments he]
  exact (high_of_atlas (I := I) hq hv h (fun j => (mul_div_cancel₀ _ hb).symm)).2.2.2

end
end HeunSpectralTrees.Finite.High
