module

public import HeunSpectralTrees.Finite.HighLengths

@[expose] public section

/-! # Uniform bounds on the relative loss of sector speed near the apex -/

namespace HeunSpectralTrees.Finite.High.Sectors

open Real Filter Topology

noncomputable section

variable {k : ℕ} (x : Sectors k)

def K := ∑ j, (1/x.r j)^k

theorem K_pos : 0 < x.K :=
  Finset.sum_pos (fun j _ => pow_pos (one_div_pos.mpr (x.hr j)) _) Finset.univ_nonempty

theorem speed_loss (j : Fin (k+1)) (t : ℝ) :
    1-x.u j t ≤ x.s t^k*(1/x.r j)^k*x.u j t := by
  have hu := (x.hA j t).trans (x.A_lt_u j t)
  have he : (x.ρ j t/x.r j)^k = x.s t^k*(1/x.r j)^k*x.u j t^k := by
    rw [← mul_pow,← mul_pow]
    congr 1
    unfold u
    have := x.hs t
    field_simp
  have hle : x.u j t^k ≤ x.u j t := by
    simpa using pow_le_pow_of_le_one hu.le (x.u_lt_one j t).le x.hk0
  calc
    1-x.u j t ≤ 1-x.A j t := sub_le_sub_left (x.A_lt_u j t).le _
    _ = (x.ρ j t/x.r j)^k := by unfold A; ring
    _ ≤ _ := by
      rw [he]
      gcongr
      · exact mul_nonneg (pow_pos (x.hs t) _).le (pow_pos (one_div_pos.mpr (x.hr j)) _).le

theorem speed_error (j : Fin (k+1)) (t : ℝ) :
    0 ≤ x.s t-x.ρ j t ∧ x.s t-x.ρ j t ≤ x.s t^(k+1)*(1/x.r j)^k := by
  have hu := (div_lt_one (x.hs t)).mp (x.u_lt_one j t)
  constructor
  · exact sub_nonneg.mpr hu.le
  have h1 := (x.speed_loss j t).trans
    (mul_le_of_le_one_right
      (mul_nonneg (pow_pos (x.hs t) _).le (pow_pos (one_div_pos.mpr (x.hr j)) _).le)
      (x.u_lt_one j t).le)
  have h2 := mul_le_mul_of_nonneg_right h1 (x.hs t).le
  rw [sub_mul,one_mul,u,div_mul_cancel₀ _ (x.hs t).ne'] at h2
  rw [pow_succ,mul_right_comm]
  exact h2

theorem deficit (t : ℝ) : P k-x.p t ≤ x.s t^k*x.K*x.p t := by
  have h (j : Fin (k+1)) : 1-x.u j t ≤ x.s t^k*x.K*x.u j t := by
    apply (x.speed_loss j t).trans
    have := (x.hA j t).trans (x.A_lt_u j t)
    have := x.hs t
    gcongr
    exact Finset.single_le_sum (f := fun i => (1/x.r i)^k)
      (fun i _ => (pow_pos (one_div_pos.mpr (x.hr i)) _).le) (Finset.mem_univ j)
  have e := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at e
  have h' := div_le_div_of_nonneg_right e x.hkR.le
  rw [sub_div,mul_div_assoc] at h'
  simpa [P,u,p,meanSpeed] using h'

end
end HeunSpectralTrees.Finite.High.Sectors
