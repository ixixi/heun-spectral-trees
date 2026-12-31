module

public import HeunSpectralTrees.Main.Domain
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # The derivative of the coefficient map at simple root labels -/
@[expose] public noncomputable section
namespace HeunSpectralTrees
open Selection Geometry Filter Topology Polynomial

variable {k : ℕ} {p v : JointPoint k}

theorem eval_monic_differentiable (z : ℂ) :
    Differentiable ℂ (fun x : JointPoint k => (monicPolynomial x.1).eval z) := by
  simp only [monicPolynomial,eval_add,eval_pow,eval_X,eval_finsetSum,eval_monomial]
  fun_prop

theorem variation_eval (p v : JointPoint k) (i : Fin (k+1)) :
    HasDerivAt (fun s : ℂ => (rootPolynomial (p + s • v).1).eval (p.1 i))
      (-v.1 i * ∏ j ∈ Finset.univ.erase i, (p.1 i - p.1 j)) 0 := by
  let g := fun s : ℂ => ∏ j ∈ Finset.univ.erase i, (p.1 i - (p.1 j + s*v.1 j))
  have hg : DifferentiableAt ℂ g 0 := by unfold g; fun_prop
  have h₁ : HasDerivAt (fun s : ℂ => p.1 i - (p.1 i + s*v.1 i)) (-v.1 i) 0 := by
    simpa only [one_mul] using!
      (((hasDerivAt_id' (0:ℂ)).mul_const (v.1 i)).const_add (p.1 i)).const_sub (p.1 i)
  have hh (s : ℂ) : (rootPolynomial (p + s • v).1).eval (p.1 i) =
      (p.1 i - (p.1 i + s*v.1 i)) * g s := by
    rw [eval_rootPolynomial,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rfl
  simp only [hh]
  simpa only [g,zero_mul,add_zero,sub_self,mul_zero] using! h₁.mul hg.hasDerivAt

theorem kernel_jointOfRoots (hi : Function.Injective p.1)
    (h : fderiv ℂ jointOfRoots p v = 0) : v = 0 := by
  let y := fun s : ℂ => p + s • v
  have hy : HasDerivAt y v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add p
  have hd := (analyticAt_jointOfRoots p).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    (0:ℂ) hy (by simp [y])
  rw [h] at hd
  refine Prod.ext (funext fun i => ?_) ?_
  · have hf := ((eval_monic_differentiable (k:=k) (p.1 i)) _).hasFDerivAt.comp_hasDerivAt
      (0:ℂ) hd
    have h₀ := variation_eval p v i
    simp only [Function.comp_def,jointOfRoots,monicPolynomial_coefficientsOfRoots,map_zero,y] at hf
    have hne : ∏ j ∈ Finset.univ.erase i, (p.1 i - p.1 j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1 (hi he.symm))
    exact neg_eq_zero.mp ((mul_eq_zero.mp (h₀.unique hf)).resolve_right hne)
  · have hf := (differentiableAt_snd (𝕜:=ℂ)).hasFDerivAt.comp_hasDerivAt (0:ℂ) hd
    rw [map_zero] at hf
    have ht : HasDerivAt (fun s : ℂ => p.2 + s * v.2) v.2 0 := by
      simpa only [one_mul] using! ((hasDerivAt_id' (0:ℂ)).mul_const v.2).const_add p.2
    exact ht.unique hf

theorem bijective_joint_derivative (hi : Function.Injective p.1) :
    Function.Bijective (fderiv ℂ jointOfRoots p) := by
  let L := (fderiv ℂ jointOfRoots p).toLinearMap
  have hinj : Function.Injective L :=
    (injective_iff_map_eq_zero L).mpr fun _ hv => kernel_jointOfRoots hi hv
  exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

end HeunSpectralTrees
