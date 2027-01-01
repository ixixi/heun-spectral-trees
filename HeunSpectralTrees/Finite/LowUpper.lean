module

public import HeunSpectralTrees.Finite.LowDecay

@[expose] public section

/-! # Holomorphicity and a boundary majorant independent of the height -/

namespace HeunSpectralTrees.Finite.Low

open HeunSpectralTrees.LowRadial Filter Set MeasureTheory Topology Complex

noncomputable section

variable {k : ℕ}

theorem upper_differentiable (X : Fin (k+1) → ℝ) (hn : ∀ j, X j ≠ 0)
    (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ (upperForm X) z := by
  unfold upperForm
  refine DifferentiableAt.mul ((differentiableAt_id (𝕜 := ℂ)).cpow_const
    (Or.inr hz.ne')) ?_
  apply DifferentiableAt.fun_finsetProd
  intro j _
  apply DifferentiableAt.cpow_const
  · fun_prop
  right
  simp only [sub_im,one_im,div_ofReal_im,zero_sub,neg_ne_zero]
  exact div_ne_zero hz.ne' (hn j)

theorem axis_regular (X : Fin (k+1) → ℝ) :
    ∀ᵐ t : ℝ, t ≠ 0 ∧ ∀ j, t ≠ X j := by
  exact (volume.ae_ne 0).and (ae_all_iff.mpr fun j => volume.ae_ne _)

theorem upper_majorant (hk : 1 < k) (X : Fin (k+1) → ℝ) (hn : ∀ j, X j ≠ 0)
    (A : ℝ) : ∀ᵐ t : ℝ, ‖upperForm X (t+A*I)‖ ≤ axisDensity X t := by
  filter_upwards [axis_regular X] with t ht
  have ha : (k:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hk)
  rw [upper_norm,axisDensity]
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr ht.1)
    (le_trans (by simp) (Complex.abs_re_le_norm _)) (sub_nonpos.mpr ha.le))
    (Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) ?_)
    (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  intro j _
  have h₁ : 1 - t/X j ≠ 0 :=
    sub_ne_zero.mpr (fun e => ht.2 j ((div_eq_iff (hn j)).mp e.symm |>.trans (one_mul _)))
  exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr h₁)
    (le_trans (by simp [div_ofReal_re]) (Complex.abs_re_le_norm _))
    (neg_nonpos.mpr (by positivity))

theorem upper_line_zero (hk : 1 < k) (X : Fin (k+1) → ℝ) (hn : ∀ j, X j ≠ 0)
    (hd : Integrable (axisDensity X)) {A : ℝ} (ha : 0 < A) :
    (∫ t : ℝ, upperForm X (t+A*I)) = 0 := by
  have hc : Continuous (fun t : ℝ => upperForm X (t+A*I)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (upper_differentiable X hn _ (by simpa using ha)).continuousAt.comp
        (by fun_prop : ContinuousAt (fun x : ℝ => (x:ℂ)+A*I) t)
  exact horizontal_zero (outer_nonneg X) (upper_differentiable X hn) (upper_decay hk X hn)
    ha (hd.mono' hc.aestronglyMeasurable (upper_majorant hk X hn A))

end
end HeunSpectralTrees.Finite.Low
