module

public import HeunSpectralTrees.LowRadial.Monomial

@[expose] public section

/-! # The triangular moment system from the regularized differential -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology MeasureTheory
noncomputable section

variable {k : ℕ}

def lowerCoeff (X : Fin (k+1) → ℂ) (n r : ℕ) :=
  ∑ j, -((k:ℂ)⁻¹) * X j ^ (n-r)

theorem leading (hk : 0 < k) (X : Fin (k+1) → ℂ) (n : ℕ) (z : ℂ) :
    modeDensity X n z = n * z^n + ∑ r ∈ Finset.range n, lowerCoeff X n r * z^r := by
  have he (x : ℂ) : (-((k:ℂ)⁻¹)) * powerChord n x z =
      (∑ r ∈ Finset.range n, -((k:ℂ)⁻¹) * x^(n-r) * z^r) + (-((k:ℂ)⁻¹)) * z^n := by
    rw [powerChord,Finset.sum_range_succ,mul_add,Finset.mul_sum,Nat.sub_self,pow_zero,mul_one]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  unfold modeDensity lowerCoeff
  simp_rw [he,Finset.sum_mul]
  rw [Finset.sum_add_distrib,Finset.sum_comm,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  push_cast
  field_simp
  ring

theorem eval_mode (hk : 0 < k) (X : Fin (k+1) → ℂ) (n : ℕ) (a : Arm) :
    a.eval (modeDensity X n) =
      n * a.moment n + ∑ r ∈ Finset.range n, lowerCoeff X n r * a.moment r := by
  have hi (b : ℂ) (r : ℕ) :
      IntegrableOn (fun s => b * (a.weight s * a.curve s ^ r)) (Ioo 0 1) :=
    (a.integrable_eval (G := fun z => z^r) (by fun_prop)).const_mul _
  have h (b w z : ℂ) : w*(b*z) = b*(w*z) := by ring
  simp only [Arm.eval,Arm.moment,leading hk,mul_add,Finset.mul_sum]
  simp_rw [show ∀ (s : ℝ) (r : ℕ) (b : ℂ), a.weight s * (b * a.curve s ^ r) =
    b * (a.weight s * a.curve s ^ r) from fun s r b => h b _ _]
  rw [integral_add (hi _ _) (integrable_finsetSum _ fun r _ => hi _ r),
    integral_finsetSum _ (fun r _ => hi _ r)]
  simp only [integral_const_mul]

theorem lift_moments (hk : 0 < k) (X : Fin (k+1) → ℂ) (A : Fin (k+1) → Arm)
    (L : (Fin (k+1) → ℂ) →L[ℂ] ℂ)
    (h0 : L (fun j => (A j).moment 0) = 0)
    (h : ∀ n, L (fun j => (A j).eval (modeDensity X n)) = 0) :
    Vanishes A L := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact hn ▸ h0
    have he := h n
    rw [show (fun j => (A j).eval (modeDensity X n)) =
        (n:ℂ) • (fun j => (A j).moment n) +
        ∑ r ∈ Finset.range n, lowerCoeff X n r • (fun j => (A j).moment r) by
          ext j
          simp [eval_mode hk,Finset.sum_apply],map_add,map_smul,map_sum] at he
    have hz : ∀ r ∈ Finset.range n, L (lowerCoeff X n r • (fun j => (A j).moment r)) = 0 := by
      intro r hr
      rw [map_smul,ih r (Finset.mem_range.mp hr),smul_zero]
    rw [Finset.sum_eq_zero hz,add_zero,smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hn)

end
end HeunSpectralTrees.LowRadial
