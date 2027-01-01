module

public import HeunSpectralTrees.LowRadial.Bank
public import HeunSpectralTrees.LowRadial.Separate
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-! # Regularity of the logarithmic sector differential -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology HeunSpectralTrees.Finite.Low MeasureTheory
noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {m j : Fin (k+1)} {z : ℂ}

theorem factor_continuous (hQ : Good Q) (hz : z.im ∈ sector Q m)
    (he : 1-exp (z-Q j) ≠ 0) : ContinuousAt (factor Q m j) z := by
  have hm : rotated Q m j z ∈ slitPlane := by
    rcases (rotated_nonneg hQ j hz).eq_or_lt with e|h
    · exact Or.inr fun hi => rotated_ne m he (Complex.ext e.symm hi)
    exact Or.inl h
  unfold factor
  apply ContinuousAt.mul
  · unfold bank
    fun_prop
  · refine ContinuousAt.cpow ?_ continuousAt_const ?_
    · unfold bank
      fun_prop
    exact hm

theorem eta_continuous (hQ : Good Q) (hz : z.im ∈ sector Q m)
    (he : ∀ j, 1-exp (z-Q j) ≠ 0) : ContinuousAt (eta Q m) z := by
  unfold eta
  apply ContinuousAt.mul
  · fun_prop
  exact product_continuousAt (g := fun y j => factor Q m j y) _
    (fun j _ => factor_continuous hQ hz (he j))

theorem eta_measurable (Q : Fin (k+1) → ℂ) (m : Fin (k+1)) : Measurable (eta Q m) := by
  unfold eta factor bank
  fun_prop

theorem eta_regular (hQ : Good Q) (hz : z.im ∈ Ioo (lo Q m) (hi Q m)) :
    DifferentiableAt ℂ (eta Q m) z ∧ eta Q m z ≠ 0 := by
  constructor
  · have hd (j : Fin (k+1)) : DifferentiableAt ℂ (factor Q m j) z := by
      have hs : ∀ᶠ z' : ℂ in 𝓝 z, z'.im ∈ Ioo (lo Q m) (hi Q m) :=
        continuous_im.continuousAt (isOpen_Ioo.mem_nhds hz)
      refine DifferentiableAt.congr_of_eventuallyEq
        (f := fun w : ℂ => (1-exp (w-Q j))^(-((k:ℂ)⁻¹))) ?_
        (hs.mono fun _ h => factor_principal hQ j h)
      refine DifferentiableAt.cpow (by fun_prop) (differentiableAt_const _) ?_
      exact sector_slit hQ _ hz
    unfold eta
    exact DifferentiableAt.mul (by fun_prop) (DifferentiableAt.fun_finsetProd fun j _ => hd j)
  · apply mul_ne_zero (mul_ne_zero (phase_ne _ _) (exp_ne_zero _))
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    rw [factor_principal hQ j hz,cpow_def_of_ne_zero (slitPlane_ne_zero (sector_slit hQ j hz))]
    exact exp_ne_zero _

theorem side_away {x y : ℝ} (he : x ≠ (Q j).re) : 1-exp ((x:ℂ)+(y:ℂ)*I-Q j) ≠ 0 := by
  intro h
  have hn := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one,norm_exp,sub_re,add_re,mul_I_re,ofReal_re,ofReal_im,neg_zero,add_zero] at hn
  exact he (sub_eq_zero.mp (Real.exp_injective (hn.symm.trans Real.exp_zero.symm)))

theorem eta_ae_continuous (hQ : Good Q) (m : Fin (k+1)) :
    ∀ᵐ x : ℝ, ContinuousOn (fun y : ℝ => eta Q m ((x:ℂ)+(y:ℂ)*I)) (sector Q m) := by
  have hs : ∀ᵐ x : ℝ, ∀ j, x ≠ (Q j).re := ae_all_iff.mpr fun _ => ae_iff.mpr (by simp)
  filter_upwards [hs] with x hx
  intro y hy
  have he : ((x:ℂ)+(y:ℂ)*I).im ∈ sector Q m := by simpa using hy
  exact ((eta_continuous hQ he (fun j => side_away (hx j))).comp_of_eq
    (f := fun y : ℝ => (x:ℂ)+(y:ℂ)*I) (by fun_prop) rfl).continuousWithinAt

end
end HeunSpectralTrees.LowRadial
