module

public import HeunSpectralTrees.Setup.Measure

/-! # Algebraic multiplicities in trace moments

Factoring an arbitrary scalar polynomial in the determinant avoids any
diagonalizability hypothesis on the matrix.
-/
@[expose] public noncomputable section
namespace HeunSpectralTrees

open Polynomial Matrix MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)

theorem roots_card_matrix : M.charpoly.roots.card = Fintype.card ι := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]

theorem det_sub_scalar (z : ℂ) :
    (M - Matrix.scalar ι z).det = (M.charpoly.roots.map (fun x => x-z)).prod := by
  have h := Multiset.prod_map_neg (M.charpoly.roots.map (fun x => z-x))
  rw [Multiset.card_map, roots_card_matrix, Multiset.map_map] at h
  simp only [Function.comp_def, neg_sub] at h
  rw [← neg_sub (Matrix.scalar ι z) M, Matrix.det_neg, ← Matrix.eval_charpoly,
    (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic M.charpoly_monic]
  exact h.symm

theorem det_aeval (p : ℂ[X]) :
    (aeval M p).det = (M.charpoly.roots.map (fun z => p.eval z)).prod := by
  have h (c : ℂ) (s : Multiset ℂ) :
      let q := C c * (s.map fun a => X - C a).prod
      (aeval M q).det = (M.charpoly.roots.map (fun z => q.eval z)).prod := by
    induction s using Multiset.induction_on with
    | empty =>
      simp [aeval_C, Matrix.algebraMap_eq_diagonal, Matrix.det_diagonal, roots_card_matrix]
    | cons z s ih =>
      dsimp only at ih ⊢
      rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, map_mul, Matrix.det_mul, ih,
        map_sub, aeval_X, aeval_C]
      change (M - Matrix.scalar ι z).det * _ = _
      rw [det_sub_scalar]
      simp only [eval_mul, eval_sub, eval_X, eval_C, Multiset.prod_map_mul]
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  exact h _ _

theorem charpoly_aeval (p : ℂ[X]) :
    (aeval M p).charpoly = ((M.charpoly.roots.map (fun z => p.eval z)).map
      (fun a => X - C a)).prod := by
  apply Polynomial.funext
  intro t
  have h := det_aeval M (C t - p)
  rw [map_sub, aeval_C] at h
  rw [Matrix.eval_charpoly]
  change (algebraMap ℂ (Matrix ι ι ℂ) t - aeval M p).det = _
  rw [h]
  simp only [eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C]

theorem trace_aeval (p : ℂ[X]) :
    (aeval M p).trace = (M.charpoly.roots.map (fun z => p.eval z)).sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly, charpoly_aeval, roots_multiset_prod_X_sub_C]

theorem trace_power (m : ℕ) :
    (M ^ m).trace = (M.charpoly.roots.map (fun z => z ^ m)).sum := by
  simpa only [aeval_X_pow, eval_pow, eval_X] using trace_aeval M (X^m)

theorem Operator.spectral_moment {k : ℕ} (A : Operator k) (n m : ℕ) :
    (∫ z, z^m ∂(A.spectralMeasure n : Measure ℂ)) =
      (A.matrix n ^ m).trace / ((n : ℂ)+1) := by
  rw [Operator.integral_spectralMeasure, trace_power, Operator.spectralRoots]

end HeunSpectralTrees
