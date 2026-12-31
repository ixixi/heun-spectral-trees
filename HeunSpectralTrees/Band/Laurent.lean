module

public import HeunSpectralTrees.Band.Symbol

/-! # Identification with the reciprocal polynomial symbol -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Polynomial LaurentPolynomial
variable {k : ℕ} (A : Operator k)

theorem signed_toLaurent (p : ℂ[X]) (i : ℤ) :
    p.toLaurent.coeff i = coeffZ p i := by
  rw [LaurentPolynomial.coeff_toLaurent, coeffZ]
  split
  next hi =>
    have h := Finsupp.mapDomain_apply_of_injective
      (Nat.castEmbedding (R := ℤ)).injective p.toFinsupp.coeff i.toNat
    rw [Nat.castEmbedding_apply, Int.toNat_of_nonneg hi] at h
    exact h
  next hi =>
    apply Finsupp.mapDomain_of_notMem_image_support
    rintro ⟨n,_,rfl⟩
    exact hi (Int.natCast_nonneg n)

/-- The sum defining the symbol gives exactly
w⁻¹ − τᵏ wᵏ Q(1/w), including the constant and extreme coefficients. -/
theorem symbol_invert (τ : ℂ) :
    A.symbol τ = T (-1) -
      LaurentPolynomial.C (τ^k) * T k * invert (A.Q k).toLaurent := by
  ext i
  obtain ⟨d, rfl⟩ : ∃ d : ℤ, i = -d := ⟨-i, (neg_neg _).symm⟩
  rw [symbol_coeff, symbolEntry, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T_apply,
    ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply, invert_apply,
    signed_toLaurent, show -(-(k : ℤ) + -d) = d + k by omega, mul_comm (τ^k)]
  simp only [neg_inj, eq_comm]

theorem symbol_reverse (τ : ℂ) :
    A.symbol τ = (1 - LaurentPolynomial.C (τ^k) * (A.Q k).reverse.toLaurent) * T (-1) := by
  rw [symbol_invert, toLaurent_reverse, A.degree_top, sub_mul, one_mul,
    mul_assoc (LaurentPolynomial.C _) (invert _ * T _) _, mul_assoc (invert _), ← T_add,
    show (↑(k+1) : ℤ) + -1 = k by omega]
  ring

end HeunSpectralTrees.Operator
