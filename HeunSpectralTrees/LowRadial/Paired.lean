module

public import HeunSpectralTrees.LowRadial.AxisField
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # A bound for the sum of the two normal kernels -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {x D N ε C : ℝ} {n d : ℂ}

theorem shifted_lower (hx : |x| ≤ C*D) (hε : 4*|ε| * C ≤ 1)
    (hD : 0 ≤ D) : |2*ε*x| ≤ D/2 := by
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have ht := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*|ε| by positivity)
  linarith [mul_le_mul_of_nonneg_right hε hD]

theorem paired_bound (hC : 0 ≤ C) (hx : |x| ≤ C*D) (hε : 4*|ε| * C ≤ 1)
    (hD : 0 < D) (hN : 0 ≤ N) :
    |(x+ε*N)/(D+2*ε*x+ε^2*N) + (x-ε*N)/(D-2*ε*x+ε^2*N)| ≤ 8*C := by
  obtain ⟨hm,hp⟩ := abs_le.mp (shifted_lower hx hε hD.le)
  have he : 0 ≤ ε^2*N := by positivity
  have hl : (D+ε^2*N)/2 ≤ D+2*ε*x+ε^2*N := by linarith
  have hr : (D+ε^2*N)/2 ≤ D-2*ε*x+ε^2*N := by linarith
  have ha : 0 < (D+ε^2*N)/2 := by positivity
  rw [div_add_div _ _ (ha.trans_le hl).ne' (ha.trans_le hr).ne',abs_div,
    abs_of_pos (mul_pos (ha.trans_le hl) (ha.trans_le hr)),
    div_le_iff₀ (mul_pos (ha.trans_le hl) (ha.trans_le hr))]
  rw [show (x+ε*N)*(D-2*ε*x+ε^2*N) + (D+2*ε*x+ε^2*N)*(x-ε*N) =
    2*x*(D-ε^2*N) by ring,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hb : |D-ε^2*N| ≤ D+ε^2*N := abs_le.mpr ⟨by linarith,by linarith⟩
  calc
    _ ≤ 2*(C*(D+ε^2*N))*(D+ε^2*N) := by
      apply mul_le_mul _ hb (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right he) hC)) (by norm_num)
    _ = 8*C*(((D+ε^2*N)/2)*((D+ε^2*N)/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hl hr ha.le (ha.trans_le hl).le)
      (by positivity)

def normalKernel (n d : ℂ) := (n*d⁻¹).re

def pairKernel (n d : ℂ) (ε : ℝ) :=
  normalKernel n (d+ε • n) + normalKernel n (d-ε • n)

theorem kernel_formula (n d : ℂ) : normalKernel n d = ⟪n,d⟫ / ‖d‖^2 := by
  rw [normalKernel,← div_eq_mul_inv,Complex.div_re,← add_div,normSq_eq_norm_sq,
    Complex.inner,mul_re,conj_re,conj_im]
  ring

theorem bound_normal (hC : 0 ≤ C) (h : |⟪n,d⟫| ≤ C*‖d‖^2) (hε : 4*|ε| * C ≤ 1) :
    |pairKernel n d ε| ≤ 8*C := by
  by_cases hd : d = 0
  · simp [hd,pairKernel,normalKernel,show 0 ≤ 8*C by positivity]
  have h' := paired_bound hC h hε (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd))
    (sq_nonneg ‖n‖)
  rw [pairKernel,kernel_formula,kernel_formula,inner_add_right,inner_sub_right,
    norm_add_sq_real,norm_sub_sq_real,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm n d,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,← mul_assoc (2:ℝ) ε]
  exact h'

end
end HeunSpectralTrees.LowRadial
