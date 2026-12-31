module

public import HeunSpectralTrees.Selection.Parameters
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Separable leading polynomials are dense in the joint space
-/

@[expose] public noncomputable section

open Filter Topology Metric Polynomial

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {D : Set (JointPoint k)} {x : JointPoint k}

theorem separable_add_constant {Q : ℂ[X]} (hd : Q.natDegree ≠ 0) :
    ∀ᶠ u in 𝓝[≠] (0 : ℂ), (Q + C u).Separable := by
  let K := (fun a ↦ -Q.eval a) '' ((derivative Q).rootSet ℂ)
  have hK : K.Finite := ((derivative Q).rootSet_finite ℂ).image _
  filter_upwards [hK.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite 0)] with u hu
  rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro a
  rw [coe_aeval_eq_eval, derivative_add, derivative_C, add_zero,
    eval_add, eval_C]
  by_contra! h
  apply hu
  refine ⟨a,?_,(eq_neg_of_add_eq_zero_right h.1).symm⟩
  rw [mem_rootSet, coe_aeval_eq_eval]
  exact ⟨derivative_ne_zero.mpr hd,h.2⟩

def perturbConstant (x : JointPoint k) (u : ℂ) : JointPoint k :=
  (fun i ↦ x.1 i + if i.val = 0 then u else 0, x.2)

theorem perturbConstant_monicPolynomial (u : ℂ) :
    monicPolynomial (perturbConstant x u).1 = monicPolynomial x.1 + C u := by
  ext i
  rw [coeff_add,coeff_C,monicPolynomial_coeff,monicPolynomial_coeff]
  by_cases hi : i < k+1
  · simp [hi,perturbConstant]
  · simp [hi]; intro he; omega

theorem separable_dense_open (hD : IsOpen D) :
    D ⊆ closure {x ∈ D | (monicPolynomial x.1).Separable} := by
  intro x hx
  have hc : Continuous (perturbConstant x) := by
    refine Continuous.prodMk (continuous_pi fun i ↦ ?_) continuous_const
    by_cases hi : i.val = 0
    · simp only [hi, ite_true]; fun_prop
    · simp only [hi, ite_false]; exact continuous_const
  have h0 : perturbConstant x 0 = x := by ext <;> simp [perturbConstant]
  have ht : Tendsto (perturbConstant x) (𝓝[≠] 0) (𝓝 x) :=
    (h0 ▸ hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hp := separable_add_constant (Q := monicPolynomial x.1)
    (by rw [monicPolynomial_degree]; omega)
  apply mem_closure_of_tendsto ht
  filter_upwards [ht.eventually (hD.mem_nhds hx),hp] with u hu hsep
  exact ⟨hu,by rw [perturbConstant_monicPolynomial]; exact hsep⟩

theorem joint_preconnected (hD : IsOpen D)
    (hc : IsPreconnected {x ∈ D | (monicPolynomial x.1).Separable}) :
    IsPreconnected D :=
  hc.subset_closure (fun _ hx ↦ hx.1) (separable_dense_open hD)

end HeunSpectralTrees.Selection
