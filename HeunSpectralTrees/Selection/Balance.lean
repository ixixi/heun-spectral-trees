module

public import HeunSpectralTrees.Selection.Ratios
public import HeunSpectralTrees.Setup.Operator
import Mathlib.Tactic.FieldSimp

/-!
# Passing an eigenpolynomial equation to the limit

We normalize the equation by the k-th power of the degree. The finite
identity uses all the lower coefficients of each individual operator.
-/

@[expose] public noncomputable section

open Polynomial Filter Topology

namespace HeunSpectralTrees.Selection

variable {k : ℕ}

/-- The j-th term after dividing the differential equation by n^k S. -/
def scaledTerm (A : Operator k) (S : ℂ[X]) (z : ℂ) (j : ℕ) : ℂ :=
  (A.Q j).eval z * ((S.natDegree : ℂ)⁻¹) ^ (k-j) *
    ∏ l ∈ Finset.range j, factor S z l

theorem scaledTerm_eq (A : Operator k) {S : ℂ[X]} {z : ℂ} {j : ℕ}
    (hd : k ≤ S.natDegree) (hj : j ≤ k) (hz₀ : S.eval z ≠ 0)
    (hz : ∀ l < k, (jet S l).eval z ≠ 0) :
    scaledTerm A S z j =
      ((A.Q j) * jet S j).eval z / ((S.natDegree : ℂ)^k * S.eval z) := by
  rw [scaledTerm, prod_factor (hj.trans hd) hz₀ (fun l hl ↦ hz l (hl.trans_le hj)),
      eval_mul, inv_pow]
  rw [show (S.natDegree : ℂ)^k = (S.natDegree : ℂ)^(k-j) * (S.natDegree : ℂ)^j by
    rw [← pow_add, Nat.sub_add_cancel hj]]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

theorem sum_scaledTerm {A : Operator k} {S : ℂ[X]} {z t : ℂ}
    (hd : k ≤ S.natDegree)
    (he : A.differential S = A.lambda S.natDegree • ((X - C t) * S))
    (hz : ∀ l < k, (jet S l).eval z ≠ 0) :
    ∑ j ∈ Finset.Icc 1 k, scaledTerm A S z j =
      (A.lambda S.natDegree / (S.natDegree : ℂ)^k) * (z-t) := by
  have hz₀ : S.eval z ≠ 0 := hz 0 A.pos
  have heval := congrArg (eval z) he
  rw [Operator.differential, eval_finsetSum, eval_smul, smul_eq_mul,
    eval_mul, eval_sub, eval_X, eval_C] at heval
  calc
    _ = ∑ j ∈ Finset.Icc 1 k,
        (A.Q j * (derivative^[j]) S).eval z / ((S.natDegree : ℂ)^k * S.eval z) :=
      Finset.sum_congr rfl fun j hj ↦
        scaledTerm_eq A hd (Finset.mem_Icc.mp hj).2 hz₀ hz
    _ = _ := by
      rw [← Finset.sum_div, heval, ← mul_assoc, mul_div_mul_right _ _ hz₀, div_mul_eq_mul_div]

/-- Evaluation convergence in the original polynomial coordinate, including
when a lower coefficient vanishes identically in the limit. -/
theorem tendsto_eval_of_tendsto_coeff {p : ℕ → ℂ[X]} {q : ℂ[X]} {d : ℕ}
    (hp : ∀ i, (p i).natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hc : ∀ l ≤ d, Tendsto (fun i ↦ (p i).coeff l) atTop (𝓝 (q.coeff l))) (z : ℂ) :
    Tendsto (fun i ↦ (p i).eval z) atTop (𝓝 (q.eval z)) := by
  have h (f : ℂ[X]) (hf : f.natDegree ≤ d) :
      f.eval z = ∑ l ∈ Finset.range (d+1), f.coeff l * z^l := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hf)]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  simp_rw [h _ (hp _), h _ hq]
  exact tendsto_finsetSum _ fun l hl ↦
    (hc l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))).mul tendsto_const_nhds

variable {A : ℕ → Operator k} {B : Operator k}
  {S : ℕ → ℂ[X]} {t : ℕ → ℂ} {z w : ℂ} {c : ℕ → ℂ}

/-- A varying sequence of eigenpolynomials. The product limit is used before
one establishes agreement of the transforms at the different derivative orders. -/
theorem limit_product
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    (he : ∀ᶠ i in atTop, (A i).differential (S i) =
      (A i).lambda (S i).natDegree • ((X - C (t i)) * S i))
    (ha : ∀ j ∈ Finset.Icc 1 k, ∀ l ≤ j+1,
      Tendsto (fun i ↦ ((A i).Q j).coeff l) atTop (𝓝 ((B.Q j).coeff l)))
    (hlam : Tendsto (fun i ↦ (A i).lambda (S i).natDegree / ((S i).natDegree : ℂ)^k)
      atTop (𝓝 1))
    (ht : Tendsto t atTop (𝓝 w))
    (hz : ∀ᶠ i in atTop, ∀ l < k, (jet (S i) l).eval z ≠ 0)
    (hc : ∀ l < k, Tendsto (fun i ↦ zeroTransform (jet (S i) l) z) atTop (𝓝 (c l))) :
    (B.Q k).eval z * (∏ l ∈ Finset.range k, c l) = z-w := by
  let a (j : ℕ) := (B.Q j).eval z * (0 : ℂ)^(k-j) * ∏ l ∈ Finset.range j, c l
  have hsum : Tendsto (fun i ↦ ∑ j ∈ Finset.Icc 1 k, scaledTerm (A i) (S i) z j)
      atTop (𝓝 (∑ j ∈ Finset.Icc 1 k, a j)) := by
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    have hle := (Finset.mem_Icc.mp hj).2
    have hq := tendsto_eval_of_tendsto_coeff
      (fun i ↦ (A i).degree_le j hj) (B.degree_le j hj) (ha j hj) z
    have hinv : Tendsto (fun i ↦ ((S i).natDegree : ℂ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat.comp hd
    exact (hq.mul (hinv.pow (k-j))).mul
      (tendsto_prod_factor hd (fun l hl ↦ hc l (hl.trans_le hle)))
  have ha0 : ∑ j ∈ Finset.Icc 1 k, a j = (B.Q k).eval z * ∏ l ∈ Finset.range k, c l := by
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_Icc.mpr ⟨B.pos, le_rfl⟩)]
    · simp [a]
    · intro j hj hjk
      have hlt := lt_of_le_of_ne (Finset.mem_Icc.mp hj).2 hjk
      simp only [a, zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero, zero_mul]
  rw [ha0] at hsum
  have hr := hlam.mul ((tendsto_const_nhds (x := z)).sub ht)
  rw [one_mul] at hr
  refine tendsto_nhds_unique_of_eventuallyEq hsum hr ?_
  filter_upwards [hd.eventually (eventually_ge_atTop k), he, hz] with i hi hi' hi''
  exact sum_scaledTerm hi hi' hi''

/-- In the complement of the moving zero, every factor is forced to be nonzero. -/
theorem factors_ne_zero {q : ℂ} (hz : z ≠ w)
    (hp : q * (∏ l ∈ Finset.range k, c l) = z-w) :
    ∀ l < k, c l ≠ 0 := by
  have h : ∏ l ∈ Finset.range k, c l ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hp
    exact hz (sub_eq_zero.mp hp.symm)
  exact fun l hl ↦ Finset.prod_ne_zero_iff.mp h l (Finset.mem_range.mpr hl)

end HeunSpectralTrees.Selection
