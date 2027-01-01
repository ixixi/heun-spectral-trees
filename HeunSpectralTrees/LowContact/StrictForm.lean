module

public import HeunSpectralTrees.LowContact.Radial
public import HeunSpectralTrees.LowRadial.Radial

@[expose] public section

/-! # Identifying the integrand on the strict chamber

The unweighted radial coefficient of the first differential is the
coefficient of the second one multiplied by the point on the ray.
-/

noncomputable section
namespace HeunSpectralTrees.LowContact
open Real HeunSpectralTrees.LowRadial

theorem lift_exponential (z : ℂ) {t : ℝ} (ht : 0 < t) (k : ℝ) :
    liftPow (t*Complex.exp z) (z.im/π) (k⁻¹) =
      ((t:ℂ)^((k:ℂ)⁻¹))*Complex.exp (z/k) := by
  have h : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [Complex.cpow_def_of_ne_zero h,← Complex.exp_add,liftPow,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg ht.le,Complex.norm_exp,
    Real.log_mul ht.ne' (exp_pos _).ne',Real.log_exp,Complex.ofReal_add,
    Complex.ofReal_log ht.le,← mul_assoc,mul_div_cancel₀ _ pi_pos.ne']
  congr 1
  push_cast
  conv => rhs;rhs;lhs;rw [← Complex.re_add_im z]
  ring

theorem density_times_t {k : ℕ} {t : ℝ} (ht : 0 < t) :
    (t:ℂ)*density k t = (t:ℂ)^((k:ℂ)⁻¹)*(1-(t:ℂ))^(-((k:ℂ)⁻¹)) := by
  have h : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [density,Complex.cpow_sub _ _ h,Complex.cpow_one,← mul_assoc,mul_div_cancel₀ _ h]

theorem strict_form {k : ℕ} (Q : Fin (k+1) → ℂ) (i : Fin (k+1))
    {t : ℝ} (ht : 0 < t) :
    radialForm Finset.univ (fun j => Complex.exp (Q j)) (t*Complex.exp (Q i))
      (Complex.exp (Q i)) k ((Q i).im/π) =
      t*Complex.exp (Q i)*Complex.exp (Q i/(k:ℂ))*density k t*
        regularPart i (Q,(t:ℂ)) := by
  have prod : (∏ j ∈ (Finset.univ : Finset (Fin (k+1))),
      (1-(t:ℂ)*Complex.exp (Q i)/Complex.exp (Q j))^(-((k:ℂ)⁻¹))) =
      (1-(t:ℂ))^(-((k:ℂ)⁻¹)) * regularPart i (Q,(t:ℂ)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
    congr 1
    unfold regularPart
    apply Finset.prod_congr rfl
    intro j _
    rw [Complex.exp_sub,mul_div_assoc]
  rw [radialForm,lift_exponential _ ht,Complex.ofReal_natCast,prod]
  calc
    _ = Complex.exp (Q i)*Complex.exp (Q i/k)*
      ((t:ℂ)^((k:ℂ)⁻¹)*(1-(t:ℂ))^(-((k:ℂ)⁻¹))) * regularPart i (Q,t) := by ring
    _ = _ := by rw [← density_times_t ht];ring

end HeunSpectralTrees.LowContact
