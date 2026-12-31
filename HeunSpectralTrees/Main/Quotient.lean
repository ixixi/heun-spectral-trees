module

public import HeunSpectralTrees.Selection.RootParameters
public import HeunSpectralTrees.Geometry.StableLabels
public import HeunSpectralTrees.Main.Joint
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Tactic.Linarith

/-! # Passing neighborhoods from root labels to coefficients -/
@[expose] public noncomputable section
namespace HeunSpectralTrees
open Selection Geometry Filter Topology Polynomial Set Metric

variable {k : ℕ}

theorem joint_surjective (k : ℕ) :
    Function.Surjective (jointOfRoots (k:=k)) := by
  rintro ⟨a,t⟩
  obtain ⟨ξ,rfl⟩ := coefficientsOfRoots_surjective k a
  exact ⟨(ξ,t),rfl⟩

theorem labelled_bound (ξ : Fin (k+1) → ℂ) : ‖ξ‖ ≤ ‖coefficientsOfRoots ξ‖ + 1 := by
  have hc : cauchyBound (rootPolynomial ξ) ≤ ‖coefficientsOfRoots ξ‖₊ + 1 := by
    rw [cauchyBound,(monic_rootPolynomial ξ).leadingCoeff,nnnorm_one,div_one,
      natDegree_rootPolynomial]
    apply add_le_add_left
    refine Finset.sup_le fun j hj => ?_
    exact nnnorm_le_pi_nnnorm (coefficientsOfRoots ξ) ⟨j,Finset.mem_range.mp hj⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have he : (rootPolynomial ξ).IsRoot (ξ i) := by
    rw [IsRoot.def,eval_rootPolynomial]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  exact (he.norm_lt_cauchyBound (monic_rootPolynomial ξ).ne_zero).le.trans hc

theorem proper_jointOfRoots (k : ℕ) : IsProperMap (jointOfRoots (k:=k)) := by
  have hf : Continuous (jointOfRoots (k:=k)) :=
    continuous_iff_continuousAt.mpr (fun x => (analyticAt_jointOfRoots x).continuousAt)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf,fun K hK => ?_⟩
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  refine (isCompact_closedBall (0:JointPoint k) (R+1)).of_isClosed_subset
    (hK.isClosed.preimage hf) ?_
  intro p hp
  have h : ‖jointOfRoots p‖ ≤ R := hR _ hp
  simp only [Prod.norm_def,jointOfRoots,max_le_iff] at h
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  exact ⟨(labelled_bound p.1).trans (add_le_add_left h.1 _),h.2.trans (le_add_of_nonneg_right zero_le_one)⟩

theorem eventually_from_labels {x : JointPoint k} {P : JointPoint k → Prop}
    (h : ∀ y, jointOfRoots y = x → ∀ᶠ p in 𝓝 y, P (jointOfRoots p)) :
    ∀ᶠ p in 𝓝 x, P p := by
  let S := {y : JointPoint k | P (jointOfRoots y)}
  have ho := ((proper_jointOfRoots k).isClosedMap (interior S)ᶜ
    isOpen_interior.isClosed_compl).isOpen_compl
  have hx : x ∈ (jointOfRoots '' (interior S)ᶜ)ᶜ := by
    rintro ⟨y,hy,he⟩
    exact hy (mem_interior_iff_mem_nhds.mpr (h y he))
  apply mem_of_superset (ho.mem_nhds hx)
  intro z hz
  obtain ⟨w,rfl⟩ := joint_surjective k z
  exact interior_subset (s:=S) (show w ∈ interior S from by_contra fun hn => hz ⟨w,hn,rfl⟩)

end HeunSpectralTrees
