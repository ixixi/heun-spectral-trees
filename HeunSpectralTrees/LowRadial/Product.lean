module

public import HeunSpectralTrees.LowRadial.Crossing

@[expose] public section

/-! # Modulus and argument of the entire integrand -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology HeunSpectralTrees.Finite.Low
open scoped Real
noncomputable section

variable {k m : ℕ} {Q : Fin (k+1) → ℂ} {s p : Fin (k+1)} {t : ℝ}

theorem all_factors (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (ht : t ∈ Ioo (0:ℝ) 1) :
    kernel i Q t = (↑(t^((k:ℝ)⁻¹-1)):ℂ) * ∏ j, sheet Q i j t := by
  rw [kernel_sheet,real_density (Ioo_subset_Icc_self ht),ofReal_mul]
  have h : sheet Q i i t = ↑((1-t)^(-((k:ℝ)⁻¹))) := by
    have he : side Q i i t = ↑(1-t) := by simp [side]
    have hf : tilt Q i i = -(π/2) := by simp [tilt,neg_div]
    have ha : (turned Q i i t).arg = π/2 := by
      rw [turned,he,arg_mul_real (sub_pos.mpr ht.2),hf,ofReal_neg,neg_mul,neg_neg,
        ofReal_div,ofReal_ofNat,exp_pi_div_two_mul_I,arg_I]
    rw [sheet_as_log he (sub_pos.mpr ht.2).ne' 0 (by rw [hf,ha,neg_add_cancel]),
      abs_of_pos (sub_pos.mpr ht.2)]
    simp
  rw [← Finset.mul_prod_erase _ (fun j => sheet Q i j t) (Finset.mem_univ i),h,mul_assoc]

theorem prod_phase (k : ℕ) {ι : Type} (v : ι → ℤ) (s : Finset ι) :
    ∏ j ∈ s, phase k (v j) = phase k (∑ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,phase_add,ih]

def netJump (X : Fin (k+1) → ℝ) (p : Fin (k+1)) (t : ℝ) :=
  ∑ q, jump X p q t

theorem line_kernel {b : ℂ} (hQ : Good Q) (hm : 1 ≤ m) (hm' : m ≤ k)
    (hb : ‖b‖ = 1) (hr : Rays Q s m b) (p : Fin (k+1)) (ht : t ∈ Ioo (0:ℝ) 1) :
    kernel (s+p) Q t = (↑(t^((k:ℝ)⁻¹-1)):ℂ) *
      (phase k (netJump (lineX Q s m) p t) *
        ↑(∏ q, |1-t*lineX Q s m p/lineX Q s m q|^(-((k:ℝ)⁻¹)))) := by
  rw [all_factors Q _ ht,← Equiv.prod_comp (Equiv.addLeft s) (fun j => sheet Q (s+p) j t)]
  change _ * (∏ q, sheet Q (s+p) (s+q) t) = _
  simp_rw [sheet_line hQ hm hm' hb hr _ _ ht]
  rw [Finset.prod_mul_distrib,prod_phase,ofReal_prod,netJump]

theorem modulus_abs (Q : Fin (k+1) → ℂ) (s : Fin (k+1)) (m : ℕ) (p : Fin (k+1)) :
    |lineX Q s m p| = modulus Q s p := by
  have h : 0 < modulus Q s p := Real.exp_pos _
  unfold lineX
  split_ifs <;> simp [abs_of_pos h]

theorem pull_density (Q : Fin (k+1) → ℂ) (s : Fin (k+1)) (m : ℕ) (p : Fin (k+1))
    (ht : 0 < t) :
    modulus Q s p ^ (k:ℝ)⁻¹ * t^((k:ℝ)⁻¹-1) *
      (∏ q, |1-t*lineX Q s m p/lineX Q s m q|^(-((k:ℝ)⁻¹))) =
    modulus Q s p * axisDensity (lineX Q s m) (t*lineX Q s m p) := by
  have h : 0 < modulus Q s p := Real.exp_pos _
  rw [axisDensity,abs_mul,abs_of_pos ht,modulus_abs,Real.mul_rpow ht.le h.le]
  rw [Real.rpow_sub_one h.ne']
  field_simp

theorem pulled_kernel {b : ℂ} (hQ : Good Q) (hm : 1 ≤ m) (hm' : m ≤ k)
    (hb : ‖b‖ = 1) (hr : Rays Q s m b) (p : Fin (k+1)) (ht : t ∈ Ioo (0:ℝ) 1) :
    (↑(modulus Q s p ^ (k:ℝ)⁻¹):ℂ)*kernel (s+p) Q t =
      ↑(modulus Q s p) * (phase k (netJump (lineX Q s m) p t) *
        axisDensity (lineX Q s m) (t*lineX Q s m p)) := by
  rw [line_kernel hQ hm hm' hb hr _ ht,mul_left_comm (modulus Q s p:ℂ),
    ← ofReal_mul,← pull_density Q s m p ht.1]
  push_cast
  ring

end
end HeunSpectralTrees.LowRadial
