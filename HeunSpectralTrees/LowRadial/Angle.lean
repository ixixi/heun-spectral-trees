module

public import HeunSpectralTrees.LowRadial.Strip
public import HeunSpectralTrees.Finite.LowArea
public import HeunSpectralTrees.Finite.LowConclusion
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-! # The branch selected by the area inequality -/

namespace HeunSpectralTrees.LowRadial
open Complex Real Set Filter Topology HeunSpectralTrees.Finite.Low InnerProductSpace
open scoped ComplexConjugate
noncomputable section

variable {k : ℕ} {v w : ℂ}

def branch (k : ℕ) (v w : ℂ) := angle k - (phaseAngle k*(w/v)).arg

theorem alpha (hk : k = 3 ∨ k = 4) : 0 < angle k ∧ angle k < π/2 := by
  have hk' : 2 < (k:ℝ) := by exact_mod_cast (show 2 < k by omega)
  unfold angle
  exact ⟨by positivity,div_lt_div_of_pos_left Real.pi_pos (by norm_num) hk'⟩

theorem halfplane_ne (h : 0 < (phaseAngle k * conj v * w).re) : v ≠ 0 ∧ w ≠ 0 := by
  constructor <;> intro e <;> simp [e] at h

theorem rotated_pos (h : 0 < (phaseAngle k * conj v * w).re) :
    0 < (phaseAngle k*(w/v)).re := by
  rw [← mul_div_assoc,Complex.div_re,← add_div]
  apply div_pos _ (normSq_pos.mpr (halfplane_ne h).1)
  simp only [mul_re,mul_im,conj_re,conj_im] at *
  linarith only [h]

theorem arg_bound (h : 0 < (phaseAngle k * conj v * w).re) :
    |(phaseAngle k*(w/v)).arg| < π/2 :=
  Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (rotated_pos h))

theorem branch_range (h : 0 < (phaseAngle k * conj v * w).re) :
    branch k v w ∈ Ioo (angle k-π/2) (angle k+π/2) := by
  unfold branch
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (arg_bound h)
  exact ⟨by linarith,by linarith⟩

theorem branch_eq (hk : k = 3 ∨ k = 4) (h : 0 < (phaseAngle k * conj v * w).re) :
    branch k v w = -(w/v).arg := by
  let z := phaseAngle k*(w/v)
  have hn : z ≠ 0 := by
    have h' : 0 < z.re := rotated_pos h
    intro he
    simp [he] at h'
  have he : w/v = Complex.exp (Complex.log z - (angle k:ℂ)*I) := by
    rw [Complex.exp_sub,exp_log hn]
    exact (mul_div_cancel_left₀ (w/v) (exp_ne_zero ((angle k:ℂ)*I))).symm
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (arg_bound h)
  obtain ⟨h₃,h₄⟩ := alpha hk
  have h₅ : (Complex.log z-(angle k:ℂ)*I).im = z.arg-angle k := by simp [Complex.log_im]
  change angle k - z.arg = -(w/v).arg
  rw [← log_im (w/v),he,Complex.log_exp,h₅]
  · ring
  · rw [h₅]; unfold z; linarith
  · rw [h₅]; unfold z; linarith

theorem branch_positive (hk : k = 3 ∨ k = 4)
    (h : 0 < (phaseAngle k * conj v * w).re) :
    0 < branch k v w ↔ (conj v*w).im < 0 := by
  rw [branch_eq hk h,neg_pos,Complex.arg_neg_iff,Complex.div_im,← sub_div,
    div_lt_iff₀ (normSq_pos.mpr (halfplane_ne h).1),zero_mul]
  simp only [mul_im,conj_re,conj_im]
  constructor <;> intro h' <;> linarith only [h']

end
end HeunSpectralTrees.LowRadial
