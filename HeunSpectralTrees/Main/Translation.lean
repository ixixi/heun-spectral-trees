module

public import HeunSpectralTrees.Setup.Spectrum
import Mathlib.Tactic.Abel
public import HeunSpectralTrees.Setup.Measure
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # Translating a chosen leading root to zero preserves the spectrum up to translation -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Polynomial

variable {k n : ℕ} (A : Operator k) (a : ℂ)

def translate : Operator k where
  Q r := taylor a (A.Q r)
  pos := A.pos
  degree_le r hr := by rw [natDegree_taylor]; exact A.degree_le r hr
  degree_top := by rw [natDegree_taylor, A.degree_top]
  monic := by rw [Monic, leadingCoeff_taylor]; exact A.monic

theorem translate_root (ha : (A.Q k).IsRoot a) : ((A.translate a).Q k).IsRoot 0 := by
  change (taylor a (A.Q k)).eval 0 = 0
  rw [taylor_eval, zero_add]
  exact ha

theorem translate_lambda (n : ℕ) : (A.translate a).lambda n = A.lambda n := by
  unfold lambda
  refine Finset.sum_congr rfl fun j hj => ?_
  change (taylor a (A.Q j)).coeff (j+1) * _ = _
  rcases (A.degree_le j hj).eq_or_lt with he|hl
  · rw [← he, coeff_taylor_natDegree, coeff_natDegree]
  rw [coeff_eq_zero_of_natDegree_lt hl, coeff_eq_zero_of_natDegree_lt
    ((natDegree_taylor (A.Q j) a).trans_lt hl)]

theorem derivative_taylor_iterate (r : ℕ) (p : ℂ[X]) :
    derivative^[r] (taylor a p) = taylor a (derivative^[r] p) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', taylor_apply,
      derivative_comp, map_add, derivative_X, derivative_C, add_zero]
    simp [taylor_apply]

theorem translate_differential (p : ℂ[X]) :
    (A.translate a).differential (taylor a p) = taylor a (A.differential p) := by
  rw [differential, differential, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derivative_taylor_iterate, taylor_mul]
  rfl

theorem translate_action (n : ℕ) (p : ℂ[X]) :
    (A.translate a).action n (taylor a p) = taylor a (A.action n p - a • p) := by
  rw [action, translate_lambda, translate_differential, action, map_sub, map_sub,
    map_smul, map_smul, taylor_mul, taylor_X, add_mul, ← smul_eq_C_mul]
  abel

def translationEquiv (n : ℕ) : degreeLT ℂ (n+1) ≃ₗ[ℂ] degreeLT ℂ (n+1) where
  toFun p := ⟨taylor a p, mem_space.mpr (by rw [natDegree_taylor]; exact mem_space.mp p.property)⟩
  invFun p := ⟨taylor (-a) p, mem_space.mpr (by rw [natDegree_taylor]; exact mem_space.mp p.property)⟩
  left_inv p := Subtype.ext (by dsimp; rw [taylor_taylor, neg_add_cancel, taylor_zero])
  right_inv p := Subtype.ext (by dsimp; rw [taylor_taylor, add_neg_cancel, taylor_zero])
  map_add' p q := Subtype.ext (map_add (taylor a) p.val q.val)
  map_smul' c p := Subtype.ext (map_smul (taylor a) c p.val)

theorem translate_charpoly (hn : A.lambda n ≠ 0) :
    ((A.translate a).matrix n).charpoly = taylor a (A.matrix n).charpoly := by
  have hn' : (A.translate a).lambda n ≠ 0 := by rwa [translate_lambda]
  have he : (A.translate a).restriction hn' =
      (translationEquiv a n).conj (A.restriction hn - a • 1) := by
    refine LinearMap.ext fun p => ?_
    obtain ⟨q,rfl⟩ := (translationEquiv a n).surjective p
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    rw [restriction_apply]
    change (A.translate a).action n (taylor a q) = taylor a (↑(A.restriction hn q) - a • (q : ℂ[X]))
    rw [restriction_apply, translate_action]
  rw [matrix_eq_toMatrix _ hn', matrix_eq_toMatrix _ hn, LinearMap.charpoly_toMatrix,
    LinearMap.charpoly_toMatrix, he, LinearEquiv.charpoly_conj, LinearMap.charpoly_sub_smul,
    taylor_apply]

/-- The multiset identity retains the algebraic multiplicity of every eigenvalue. -/
theorem translate_spectralRoots (hn : A.lambda n ≠ 0) :
    (A.translate a).spectralRoots n = (A.spectralRoots n).map (· - a) := by
  rw [spectralRoots, translate_charpoly _ _ hn, taylor_apply, spectralRoots]
  simpa using (A.matrix n).charpoly.roots_comp_C_mul_X_add_C (1 : ℂ) a isUnit_one

end HeunSpectralTrees.Operator
