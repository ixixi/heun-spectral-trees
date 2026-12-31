module

public import HeunSpectralTrees.Setup.Separation
public import HeunSpectralTrees.Setup.Spectrum

/-! # Exact degree, uniformly in the lower-order coefficients -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator
open Polynomial Filter
variable {k : ℕ} (A : Operator k)

theorem eigen_degree {n : ℕ} {p : ℂ[X]} {t : ℂ}
    (hsep : ∀ m < n, (A.lambda m).re < (A.lambda n).re)
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ n)
    (he : A.differential p = A.lambda n • ((X - C t) * p)) :
    p.natDegree = n := by
  by_contra hne
  exact (hsep _ (lt_of_le_of_ne hdeg hne)).ne (congrArg Complex.re (A.eigen_lambda hp he))

theorem charpoly_root_iff_exact {n : ℕ} (hn : A.lambda n ≠ 0)
    (hsep : ∀ m < n, (A.lambda m).re < (A.lambda n).re) (t : ℂ) :
    (A.matrix n).charpoly.IsRoot t ↔ ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree = n ∧
      A.differential p = A.lambda n • ((X - C t) * p) := by
  rw [A.charpoly_root_iff hn]
  exact ⟨fun ⟨p,hp,hd,he⟩ => ⟨p,hp,A.eigen_degree hsep hp hd he,he⟩,
    fun ⟨p,hp,hd,he⟩ => ⟨p,hp,hd.le,he⟩⟩

theorem uniform_separation (R : ℝ) :
    ∀ᶠ n in atTop, ∀ B : Operator k, B.separationCost ≤ R →
      B.lambda n ≠ 0 ∧ ∀ m < n, (B.lambda m).re < (B.lambda n).re := by
  obtain ⟨N,hN⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop (N+k)] with n hn
  intro B hB
  have hk : k ≤ n := by omega
  have hsep : ∀ m < n, (B.lambda m).re < (B.lambda n).re :=
    fun m hm => B.lambda_re_lt hm hk (hB.trans_lt (hN.trans_le (Nat.cast_le.mpr (by omega))))
  have h0 := hsep 0 (B.pos.trans_le hk)
  rw [B.lambda_zero] at h0
  exact ⟨fun hz => h0.ne (congrArg Complex.re hz.symm), hsep⟩

theorem eventually_charpoly_root_iff_exact :
    ∀ᶠ n in atTop, ∀ t : ℂ, (A.matrix n).charpoly.IsRoot t ↔
      ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree = n ∧
        A.differential p = A.lambda n • ((X - C t) * p) := by
  filter_upwards [A.eventually_separated] with n hn
  exact A.charpoly_root_iff_exact hn.1 hn.2

end HeunSpectralTrees.Operator
