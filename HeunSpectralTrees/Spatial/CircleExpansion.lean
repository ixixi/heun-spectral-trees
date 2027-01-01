module

public import HeunSpectralTrees.Spatial.CircleParseval
public import HeunSpectralTrees.Spatial.CirclePieces
public import Mathlib.Analysis.PSeries

@[expose] public section

/-! # Absolute convergence and pointwise recovery from finitely many smooth arcs -/

namespace HeunSpectralTrees.Spatial.Circle

open MeasureTheory Real Set AddCircle

noncomputable section

attribute [local instance] period

theorem absolute {f d : ℝ → ℂ} (hd : Regular d)
    (h : ∀ n, coeff d n = -Complex.I*(n:ℂ)*coeff f n) :
    Summable (coeff f) := by
  have h₁ := Real.summable_one_div_int_pow.mpr (show 1 < (2:ℕ) by decide)
  have h₂ := (parseval_sq hd).summable
  have h₃ := (hasSum_ite_eq (0:ℤ) ‖coeff f 0‖).summable
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ ((h₁.add h₂).add h₃)
  intro n
  by_cases hn : n=0
  · subst n
    simp
  rw [ite_eq_right hn,add_zero,h,norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,
    show ‖(n:ℂ)‖ = |(n:ℝ)| by
      simpa only [Complex.ofReal_intCast] using Complex.norm_real (n:ℝ) |>.trans (Real.norm_eq_abs _),
    mul_pow,sq_abs]
  have hp : 0 < (n:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hn)
  field_simp
  rw [le_div_iff₀ hp]
  nlinarith only [sq_nonneg ((n:ℝ)^2*‖coeff f n‖-1),sq_nonneg ((n:ℝ)^2*‖coeff f n‖)]

theorem period_lift {f : ℝ → ℂ} (hp : Function.Periodic f (2*π)) (θ : ℝ) :
    liftIoc (2*π) 0 f (θ : AddCircle (2*π)) = f θ := by
  obtain ⟨u,hu,he⟩ := eq_coe_Ioc (θ : AddCircle (2*π))
  rw [← he,liftIoc_zero_coe_apply hu]
  exact congrArg hp.lift he

theorem expansion_of_summable {f : ℝ → ℂ} (hf : Continuous f)
    (hp : Function.Periodic f (2*π)) (hs : Summable (coeff f)) (θ : ℝ) :
    HasSum (fun n : ℤ => coeff f n * Complex.exp (-Complex.I*(n:ℂ)*(θ:ℂ))) (f θ) := by
  let F : C(AddCircle (2*π), ℂ) :=
    ⟨liftIoc (2*π) 0 f,liftIoc_zero_continuous
      (by simpa only [zero_add] using (hp 0).symm) hf.continuousOn⟩
  have he (n : ℤ) : fourierCoeff F (-n) = coeff f n := lift_eq f n
  have hu : Summable (fourierCoeff F) := by
    apply (Equiv.neg ℤ).summable_iff.mp
    simpa only [Function.comp_def,Equiv.neg_apply,he] using hs
  have hv : F (θ : AddCircle (2*π)) = f θ := period_lift hp θ
  have ht := (Equiv.neg ℤ).hasSum_iff.mpr
    (has_pointwise_sum_fourier_series_of_summable hu (θ : AddCircle (2*π)))
  simpa only [hv,Function.comp_def,Equiv.neg_apply,he,fourier_angle,smul_eq_mul,
    Int.cast_neg,mul_neg,neg_mul] using ht

theorem expansion {f d : ℝ → ℂ} (hf : Continuous f)
    (hp : Function.Periodic f (2*π)) (hi : Regular d) (s : Finset ℝ)
    (hd : ∀ θ ∈ Ioo 0 (2*π), θ ∉ s → HasDerivAt f (d θ) θ) (θ : ℝ) :
    HasSum (fun n : ℤ => coeff f n * Complex.exp (-Complex.I*(n:ℂ)*(θ:ℂ))) (f θ) :=
  expansion_of_summable hf hp (absolute hi (coeff_derivative hf hp hi s hd)) θ

end
end HeunSpectralTrees.Spatial.Circle
