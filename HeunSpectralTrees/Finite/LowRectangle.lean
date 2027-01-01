module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Vanishing of the integral on a horizontal line in the upper half-plane -/

namespace HeunSpectralTrees.Finite.Low

open MeasureTheory Filter Complex Set Topology

noncomputable section

def QuadraticDecay (f : ℂ → ℂ) (C : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ z : ℂ, 0 < z.im → R ≤ ‖z‖ → ‖f z‖ ≤ C/R^2

theorem rectangle_top {f : ℂ → ℂ} {C A R : ℝ} (hC : 0 ≤ C)
    (ha : 0 < A) (hr : A ≤ R)
    (hd : ∀ z : ℂ, 0 < z.im → R ≤ ‖z‖ → ‖f z‖ ≤ C/R^2)
    (hf : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z) :
    ‖∫ t in (-R)..R, f (t + A*I)‖ ≤ 4*C/R := by
  have hp : 0 < R := ha.trans_le hr
  have he := integral_boundary_rect_eq_zero_of_differentiableOn f
    (⟨-R,A⟩ : ℂ) (⟨R,R⟩ : ℂ) (by
      intro z hz
      have h : z.im ∈ uIcc A R := hz.2
      rw [uIcc_of_le hr] at h
      exact (hf z (ha.trans_le h.1)).differentiableWithinAt)
  dsimp only [smul_eq_mul] at he
  have hb : ‖∫ t in (-R)..R, f (t+R*I)‖ ≤ 2*C/R := by
    have h (t : ℝ) (_ : t ∈ uIoc (-R) R) : ‖f (t+R*I)‖ ≤ C/R^2 := by
      apply hd
      · simpa using hp
      exact le_trans (by simp) (Complex.im_le_norm _)
    apply (intervalIntegral.norm_integral_le_of_norm_le_const h).trans
    rw [abs_of_pos (by linarith : 0 < R - -R)]
    exact le_of_eq (by field_simp; ring)
  have hv (b : ℝ) (hbr : |b| = R) :
      ‖I*(∫ t in A..R, f (b+t*I))‖ ≤ C/R := by
    have h (t : ℝ) (ht : t ∈ uIoc A R) : ‖f (b+t*I)‖ ≤ C/R^2 := by
      rw [uIoc_of_le hr] at ht
      apply hd
      · simpa using ha.trans ht.1
      exact le_trans (by simp [hbr]) (Complex.abs_re_le_norm _)
    rw [norm_mul,norm_I,one_mul]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const h).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hr)]
    calc
      _ ≤ C/R^2*R := mul_le_mul_of_nonneg_left (sub_le_self _ ha.le) (by positivity)
      _ = C/R := by field_simp
  have h₁ := hv R (abs_of_pos hp)
  have h₂ := hv (-R) (by rw [abs_neg,abs_of_pos hp])
  rw [sub_eq_zero,← eq_sub_iff_add_eq,sub_eq_iff_eq_add] at he
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add h₂ h₁)) hb).trans (by ring_nf; exact le_rfl))

theorem horizontal_zero {f : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z)
    (hd : QuadraticDecay f C) {A : ℝ} (ha : 0 < A)
    (hi : Integrable (fun t : ℝ => f (t+A*I))) : (∫ t : ℝ, f (t+A*I)) = 0 := by
  have h := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot (tendsto_id (α := ℝ))
  have h₀ : Tendsto (fun R : ℝ => 4*C/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  apply norm_eq_zero.mp
  apply tendsto_nhds_unique h.norm
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₀
  filter_upwards [hd,eventually_ge_atTop A] with R hr hR
  exact rectangle_top hC ha hR hr hf

end
end HeunSpectralTrees.Finite.Low
