module

public import HeunSpectralTrees.LowContact.VariableTips
public import HeunSpectralTrees.LowRadial.Ordered

@[expose] public section

/-! # The normalization of the ordered branches -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k : ℕ}

def tips (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) := Complex.exp (Q i)

def scalar (Q : Fin (k+1) → ℂ) :=
  ∏ j, Complex.exp (-(Q j + π*Complex.I)/(k:ℂ))

theorem scalar_ne (Q : Fin (k+1) → ℂ) : scalar Q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _

theorem scalar_cont (k : ℕ) : Continuous (@scalar k) := by unfold scalar; fun_prop

theorem exp_root_pow (hk : k ≠ 0) (z : ℂ) : Complex.exp (z/(k:ℂ))^k=Complex.exp z := by
  rw [← Complex.exp_nat_mul,mul_div_cancel₀ _ (by exact_mod_cast hk)]

theorem scalar_power (hk : k ≠ 0) (Q : Fin (k+1) → ℂ) :
    scalar Q ^ k = ∏ j, (-tips Q j)⁻¹ := by
  rw [scalar,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [exp_root_pow hk,Complex.exp_neg,Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]
  rfl

theorem sheet_power (hk : k ≠ 0) (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) (t : ℝ) :
    sheet Q i j t ^ k = (LowRadial.side Q i j t)⁻¹ := by
  rw [sheet,mul_pow,Complex.cpow_neg,inv_pow,Complex.cpow_nat_inv_pow _ hk]
  rw [show (↑(LowRadial.tilt Q i j):ℂ) * Complex.I * -((k:ℂ)⁻¹) =
      -(↑(LowRadial.tilt Q i j) * Complex.I) / k by ring,exp_root_pow hk]
  have he := Complex.exp_ne_zero (-((LowRadial.tilt Q i j:ℂ)*Complex.I))
  rw [turned,mul_inv,← mul_assoc,mul_inv_cancel₀ he,one_mul]

theorem density_power (hk : k ≠ 0) (t : ℝ) :
    ((t:ℂ)*density k t)^k = (t:ℂ)*(1-(t:ℂ))⁻¹ := by
  by_cases h : (t:ℂ)=0
  · simp [h,zero_pow hk]
  rw [density,← mul_assoc,Complex.cpow_sub _ _ h,Complex.cpow_one,
    mul_div_cancel₀ _ h,mul_pow,Complex.cpow_nat_inv_pow _ hk,Complex.cpow_neg,inv_pow,
    Complex.cpow_nat_inv_pow _ hk]

theorem kernel_power (hk : k ≠ 0) (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (t : ℝ) :
    ((t:ℂ)*LowRadial.kernel i Q t)^k = (t:ℂ)*∏ j, (LowRadial.side Q i j t)⁻¹ := by
  rw [kernel_sheet,← mul_assoc,mul_pow,density_power hk,← Finset.prod_pow,
      ← Finset.mul_prod_erase _ (fun j => (LowRadial.side Q i j t)⁻¹) (Finset.mem_univ i),
      show LowRadial.side Q i i t = 1 - (t:ℂ) by simp [LowRadial.side],mul_assoc]
  simp_rw [sheet_power hk]

end Broken
end HeunSpectralTrees.LowContact.Motion
