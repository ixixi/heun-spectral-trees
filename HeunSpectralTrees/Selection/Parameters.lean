module

public import HeunSpectralTrees.Selection.Pencil
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The joint parameter space of a monic leading polynomial and a spectral point
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Metric

namespace HeunSpectralTrees.Selection

abbrev JointPoint (k : ℕ) := (Fin (k+1) → ℂ) × ℂ

variable {k : ℕ} (a : Fin (k+1) → ℂ) (A : Operator k)

def monicPolynomial : ℂ[X] := X^(k+1) + ∑ i : Fin (k+1), monomial i (a i)

theorem monicPolynomial_coeff (j : ℕ) :
    (monicPolynomial a).coeff j =
      if h : j < k+1 then a ⟨j,h⟩ else if j = k+1 then 1 else 0 := by
  rw [monicPolynomial,coeff_add, coeff_X_pow, finsetSum_coeff]
  by_cases h : j < k+1
  · rw [Finset.sum_eq_single (⟨j,h⟩ : Fin (k+1))]
    · simp [h, h.ne]
    · intro i _ hi
      have hne : i.val ≠ j := fun he ↦ hi (Fin.ext he)
      simp [coeff_monomial, hne]
    · simp
  · have hn (i : Fin (k+1)) : i.val ≠ j := by omega
    simp [coeff_monomial, hn, h]

theorem monicPolynomial_degree : (monicPolynomial a).natDegree = k+1 := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_)
    (le_natDegree_of_ne_zero ?_)
  · simp [monicPolynomial_coeff, hj.not_gt, hj.ne']
  · simp [monicPolynomial_coeff]

theorem monicPolynomial_monic : (monicPolynomial a).Monic := by
  rw [Monic,leadingCoeff,monicPolynomial_degree]
  simp [monicPolynomial_coeff]

def withLeading : Operator k where
  Q j := if j = k then monicPolynomial a else A.Q j
  pos := A.pos
  degree_le j hj := by
    split
    · subst j; exact (monicPolynomial_degree a).le
    · exact A.degree_le j hj
  degree_top := by simpa using monicPolynomial_degree a
  monic := by simpa using monicPolynomial_monic a

theorem withLeading_top : (withLeading a A).Q k = monicPolynomial a := ite_eq_left rfl

theorem monicPolynomial_of_coeff {Q : ℂ[X]} (hd : Q.natDegree = k+1) (hm : Q.Monic) :
    monicPolynomial (k := k) (fun i ↦ Q.coeff i) = Q := by
  ext j
  rw [monicPolynomial_coeff]
  split
  · rfl
  · split
    · subst j; rw [← hd, coeff_natDegree, hm.leadingCoeff]
    · exact (coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega)).symm

theorem recover_monicPolynomial :
    monicPolynomial (k := k) (fun i ↦ (A.Q k).coeff i) = A.Q k :=
  monicPolynomial_of_coeff A.degree_top A.monic

theorem recover_operator :
    withLeading (k := k) (fun i ↦ (A.Q k).coeff i) A = A := by
  have he : (withLeading (k := k) (fun i ↦ (A.Q k).coeff i) A).Q = A.Q := by
    ext j : 1
    simp only [withLeading, recover_monicPolynomial]
    split <;> simp_all
  exact (by cases A; simp_all [withLeading])

theorem leading_line (x y : JointPoint k) :
    LeadingLine (fun s ↦ withLeading (x + s • y).1 A) := by
  constructor
  · intro s j _ hj
    simp only [withLeading, ite_eq_right hj.ne]
  · intro s
    ext j
    simp only [withLeading_top, coeff_add, coeff_smul, coeff_sub, monicPolynomial_coeff,
      zero_smul, one_smul, add_zero, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    split <;> ring

theorem continuous_leading_coeff (j l : ℕ) :
    Continuous (fun x : JointPoint k ↦ ((withLeading x.1 A).Q j).coeff l) := by
  by_cases hj : j = k
  · simp only [hj, withLeading_top, monicPolynomial_coeff]
    split
    · exact (continuous_apply _).comp continuous_fst
    · exact continuous_const
  · simp only [withLeading, ite_eq_right hj]
    exact continuous_const

end HeunSpectralTrees.Selection
