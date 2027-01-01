module

public import HeunSpectralTrees.LowRadial.LiftOrder
public import HeunSpectralTrees.LowRadial.Labels

@[expose] public section

/-! # The common factor for a cyclic change of the starting ray -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology HeunSpectralTrees.Finite.Low
open scoped Real
noncomputable section

variable {k m : ℕ} {Q : Fin (k+1) → ℂ} {s : Fin (k+1)}

def startIndex (m : ℕ) (r : Fin (k+1)) : ℤ :=
  if r.val < m then -(2*(r.val:ℤ)) else 1-2*(r.val:ℤ)

def initialAngle (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :=
  ((Q i).im - 2 * i.val * π)/(k:ℝ)

def scale (Q : Fin (k+1) → ℂ) (s : Fin (k+1)) :=
  exp ((initialAngle Q s:ℂ)*I)

theorem scale_ne (Q : Fin (k+1) → ℂ) (s : Fin (k+1)) : scale Q s ≠ 0 := exp_ne_zero _

theorem initial_angle {b : ℂ} (hQ : Good Q) (hm : 1 ≤ m) (hm' : m ≤ k)
    (hr : Rays Q s m b) (r : Fin (k+1)) :
    initialAngle Q (s+r) = initialAngle Q s + startIndex m r * angle k +
      if wrap s r then 2*π else 0 := by
  have hl := rays_angles hQ hm hm' hr r
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  unfold lifted at hl
  unfold initialAngle startIndex angle
  by_cases e : wrap s r
  · have he : ((s+r).val:ℝ) = s.val+r.val-((k:ℝ)+1) := by
      rw [do_wrap e,Nat.cast_sub e]; push_cast; rfl
    rw [he,ite_eq_left e]
    rw [ite_eq_left e] at hl
    split_ifs at hl ⊢ <;> push_cast <;> field_simp <;> linarith only [hl]
  · rw [no_wrap e,ite_eq_right e]
    rw [ite_eq_right e] at hl
    split_ifs at hl ⊢ <;> push_cast <;> field_simp <;> linarith only [hl]

theorem radial_factor (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :
    radialFactor Q i = exp ((initialAngle Q i:ℂ)*I) *
      ↑(Real.exp (Q i).re ^ (k:ℝ)⁻¹) := by
  rw [radialFactor,phase,← exp_add,Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp,ofReal_exp,← exp_add]
  unfold initialAngle angle
  congr 1
  conv_lhs => rhs; lhs; rw [← re_add_im (Q i)]
  push_cast
  simp only [div_eq_mul_inv]
  ring

theorem radial_scaled {b : ℂ} (hQ : Good Q) (hm : 1 ≤ m) (hm' : m ≤ k)
    (hr : Rays Q s m b) (r : Fin (k+1)) :
    radialFactor Q (s+r) = scale Q s * phase k (startIndex m r) *
      ↑(modulus Q s r ^ (k:ℝ)⁻¹) := by
  rw [radial_factor,initial_angle hQ hm hm' hr,scale,phase,← exp_add,modulus]
  split_ifs
  · rw [ofReal_add,ofReal_add,add_mul,add_mul,ofReal_mul,ofReal_mul,ofReal_ofNat,exp_periodic]
  · rw [add_zero,ofReal_add,add_mul]

end
end HeunSpectralTrees.LowRadial
