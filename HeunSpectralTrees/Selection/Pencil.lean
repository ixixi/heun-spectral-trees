module

public import HeunSpectralTrees.Setup.Measure
public import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Tactic.Module

/-!
# Determinants restricted to complex lines

For the continuation argument all lower coefficients are fixed in the
original coordinate. Monicity makes the scaling factor constant, so no
clearing of denominators is necessary.
-/

@[expose] public noncomputable section

open Polynomial

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {A : ℂ → Operator k}

/-- A line of leading polynomials, with fixed lower coefficients. -/
def LeadingLine (A : ℂ → Operator k) : Prop :=
  (∀ s j, 1 ≤ j → j < k → (A s).Q j = (A 0).Q j) ∧
    ∀ s, (A s).Q k = (A 0).Q k + s • ((A 1).Q k - (A 0).Q k)

theorem LeadingLine.lambda_eq (h : LeadingLine A) (s : ℂ) (n : ℕ) :
    (A s).lambda n = (A 0).lambda n := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
  rcases hj₂.eq_or_lt with hj | hj
  · subst j
    rw [Operator.top_coeff, Operator.top_coeff]
  · rw [h.1 s j hj₁ hj]

theorem LeadingLine.differential_eq (h : LeadingLine A) (s : ℂ) (p : ℂ[X]) :
    (A s).differential p = (A 0).differential p +
      s • ((A 1).differential p - (A 0).differential p) := by
  rw [Operator.differential, Operator.differential, Operator.differential,
    ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
  rcases hj₂.eq_or_lt with hj | hj
  · subst j
    rw [h.2 s, add_mul, smul_mul_assoc, sub_mul]
  · rw [h.1 s j hj₁ hj, h.1 1 j hj₁ hj, sub_self, smul_zero, add_zero]

theorem LeadingLine.action_eq (h : LeadingLine A) (s : ℂ) (n : ℕ) (p : ℂ[X]) :
    (A s).action n p = (A 0).action n p +
      s • ((A 1).action n p - (A 0).action n p) := by
  simp only [Operator.action, h.lambda_eq s, h.lambda_eq 1, h.differential_eq s]
  module

theorem LeadingLine.matrix_eq (h : LeadingLine A) (s : ℂ) (n : ℕ) :
    (A s).matrix n = (A 0).matrix n + s • ((A 1).matrix n - (A 0).matrix n) := by
  ext i j
  simp only [Operator.matrix, Matrix.of_apply, h.action_eq s, coeff_add, coeff_smul,
    coeff_sub, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]

def pencil {d : ℕ} (B C₀ : Matrix (Fin d) (Fin d) ℂ) : ℂ[X] :=
  Matrix.det ((X : ℂ[X]) • B.map C + C₀.map C)

theorem pencil_degree {d : ℕ} (B C₀ : Matrix (Fin d) (Fin d) ℂ) :
    (pencil B C₀).natDegree ≤ d := by
  simpa only [Fintype.card_fin, pencil] using! natDegree_det_X_add_C_le B C₀

theorem eval_pencil {d : ℕ} (B C₀ : Matrix (Fin d) (Fin d) ℂ) (s : ℂ) :
    (pencil B C₀).eval s = (s • B + C₀).det := by
  rw [pencil, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp
  exact mul_comm _ _

theorem LeadingLine.charpoly_eval (h : LeadingLine A) (u v : ℂ) (n : ℕ) :
    ∃ p : ℂ[X], p.natDegree ≤ n+1 ∧
      ∀ s : ℂ, ((A s).matrix n).charpoly.eval (u + s*v) = p.eval s := by
  let B := Matrix.scalar (Fin (n+1)) v - ((A 1).matrix n - (A 0).matrix n)
  let C₀ := Matrix.scalar (Fin (n+1)) u - (A 0).matrix n
  refine ⟨pencil B C₀,pencil_degree _ _,fun s ↦ ?_⟩
  rw [eval_pencil, Matrix.eval_charpoly, h.matrix_eq s]
  congr 1
  have hscalar : Matrix.scalar (Fin (n+1)) (u + s*v) =
      Matrix.scalar _ u + s • Matrix.scalar _ v := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hscalar]
  unfold B C₀
  module

end HeunSpectralTrees.Selection
