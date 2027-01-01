module

public import HeunSpectralTrees.LowRadial.ShoreFactor

@[expose] public section

/-! # Changing shores, including the seam where the lift increases by a turn -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology HeunSpectralTrees.Finite.Low
open scoped Real
noncomputable section

variable {k : ℕ}

theorem high_exp (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) (x : ℝ) :
    exp ((x:ℂ)+(hi Q (i-1):ℂ)*I-Q j) = ↑(tipParameter Q i x)*exp (Q i-Q j) := by
  rw [← low_exp,hi,sub_add_cancel,lo]
  split_ifs
  · rw [ofReal_add,ofReal_mul,ofReal_ofNat,add_mul,← add_assoc,
      add_sub_right_comm,exp_periodic]
  · rw [add_zero]

theorem high_others (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) (x : ℝ) (hj : j ≠ i) :
    factor Q (i-1) j ((x:ℂ)+(hi Q (i-1):ℂ)*I) = sheet Q i j (tipParameter Q i x) := by
  unfold factor sheet turned side
  simp only [add_im,ofReal_im,mul_I_im,ofReal_re,zero_add,high_exp,high_bank,ite_eq_right hj]

theorem high_own (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (x : ℝ) :
    factor Q (i-1) i ((x:ℂ)+(hi Q (i-1):ℂ)*I) = plusRoot k (1-tipParameter Q i x) := by
  unfold factor plusRoot
  simp only [add_im,ofReal_im,mul_I_im,ofReal_re,zero_add,high_exp,high_bank,ite_true,
    ofReal_div,ofReal_ofNat,sub_self,exp_zero,mul_one,ofReal_sub,ofReal_one,
    exp_neg,exp_pi_div_two_mul_I,inv_I]

def logLead (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (x : ℝ) :=
  phase k (-(2*(i.val:ℤ))) * exp (((x:ℂ)+(lo Q i:ℂ)*I)/(k:ℂ))

theorem low_lead (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (x : ℝ) :
    phase k (-(2*((i.val:ℤ)+1))) * exp (((x:ℂ)+(lo Q i:ℂ)*I)/(k:ℂ)) =
      (phase k 2)⁻¹ * logLead Q i x := by
  rw [logLead,← mul_assoc,← phase_rev,← phase_add]
  congr 2
  ring

theorem high_lead (hk : 1 < k) (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (x : ℝ) :
    phase k (-(2*(((i-1).val:ℤ)+1))) * exp (((x:ℂ)+(hi Q (i-1):ℂ)*I)/(k:ℂ)) =
      logLead Q i x := by
  rw [hi,sub_add_cancel,logLead,lo]
  split_ifs with h
  · have he : i = 0 := (sub_add_cancel i 1).symm.trans (by rw [h,Fin.last_add_one])
    rw [h,Fin.val_last,he,Fin.val_zero,Nat.cast_zero,mul_zero,neg_zero,phase_zero,one_mul]
    rw [show -(2*((k:ℤ)+1)) = -((k:ℤ)+k)+(-2) by ring,phase_add,phase_rev,phase_add,
      phase_pi (by omega),neg_mul_neg,one_mul,inv_one,one_mul,phase,← exp_add]
    congr 1
    unfold angle
    push_cast
    ring
  · have hv : (i-1).val + 1 = i.val := by
      rw [← Fin.val_add_one_of_lt (lt_of_le_of_ne (i-1).le_last h),sub_add_cancel]
    rw [add_zero,show (((i-1).val:ℤ)+1) = i.val by exact_mod_cast hv]

theorem g_eq (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (x : ℝ) :
    g Q i x = (phase k 2)⁻¹ * logLead Q i x *
      (sheet Q i i (tipParameter Q i x) *
        ∏ j ∈ Finset.univ.erase i, sheet Q i j (tipParameter Q i x)) := by
  unfold g eta
  rw [low_lead]
  simp_rw [low_factor]
  rw [Finset.mul_prod_erase _ (fun j => sheet Q i j (tipParameter Q i x)) (Finset.mem_univ i)]

theorem f_eq (hk : 1 < k) (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (x : ℝ) :
    f Q i x = logLead Q i x * (plusRoot k (1-tipParameter Q i x) *
        ∏ j ∈ Finset.univ.erase i, sheet Q i j (tipParameter Q i x)) := by
  unfold f eta
  rw [high_lead hk,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),high_own]
  congr 2
  exact Finset.prod_congr rfl fun j hj => high_others _ _ _ _ (Finset.mem_erase.mp hj).1

end
end HeunSpectralTrees.LowRadial
