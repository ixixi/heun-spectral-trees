module

public import HeunSpectralTrees.LowContact.ContactState

@[expose] public section

/-! # The equal-length star and its rotation character -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ}

theorem regular_good (hk : 1 < k) : regular k ∈ tube k := by
  intro i
  rw [gap_regular]
  refine ⟨by positivity,?_⟩
  rw [div_lt_iff₀ (by positivity : 0 < (k:ℝ)+1),mul_comm π]
  exact mul_lt_mul_of_pos_right (by linarith [show (1:ℝ) < k by exact_mod_cast hk]) pi_pos

theorem regular_zero (k : ℕ) : regular k 0 = 0 := by
  apply Complex.ext <;> simp [regular]

theorem tip_zero (k : ℕ) : tips (regular k) 0=1 := by rw [tips,regular_zero,Complex.exp_zero]

theorem tip_norm (k : ℕ) (i : Fin (k+1)) : ‖tips (regular k) i‖ = 1 := by
  rw [tips,Complex.norm_exp];exact Real.exp_zero

theorem tip_add (i j : Fin (k+1)) :
    tips (regular k) (i+j)=tips (regular k) i*tips (regular k) j := by
  unfold tips
  rw [← Complex.exp_add]
  by_cases h : i.val+j.val<k+1
  · congr 1
    apply Complex.ext
    · simp [regular]
    simp only [regular,Complex.add_im,Fin.val_add,Nat.mod_eq_of_lt h]
    push_cast;ring
  have he : regular k i + regular k j = regular k (i+j) + 2*π*Complex.I := by
    apply Complex.ext
    · simp [regular]
    simp only [regular,Complex.add_im,Fin.val_add,Nat.mod_eq_sub_mod (not_lt.mp h),
      Nat.mod_eq_of_lt (show i.val+j.val-(k+1)<k+1 by omega),Complex.mul_I_im,
      Complex.mul_re,Complex.re_ofNat,Complex.ofReal_re,Complex.im_ofNat,zero_mul,sub_zero,
      Nat.cast_sub (not_lt.mp h)]
    push_cast;field_simp;ring
  rw [he,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

theorem initial_phase (hk : 0 < k) (j : Fin (k+1)) :
    tips (regular k) j * Complex.exp (regular k j/k) = phase k (2*j.val) := by
  rw [tips,← Complex.exp_add,phase,angle]
  congr 1
  have he : regular k j = ((↑((j.val:ℝ)*(2*π/((k:ℝ)+1)))):ℂ) * Complex.I := by
    apply Complex.ext <;> simp only [regular,Complex.mul_I_re,Complex.ofReal_im,neg_zero,Complex.mul_I_im,Complex.ofReal_re]
  rw [he]
  push_cast
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hm : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  field_simp

end Broken
end HeunSpectralTrees.LowContact.Motion
