module

public import HeunSpectralTrees.Selection.JointLocus

/-!
# Restoring the moving mark by simultaneous translation
-/

@[expose] public section

open Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ}

theorem labelled_origin_mem (hk : 2 ≤ k) {X : Fin (k+1) → ℂ}
    (hx : X ∈ oneRayRoots k) (t : ℂ) :
    jointOfRoots ((fun i ↦ t + X i),t) ∈
      {x ∈ oneRayDomain k | (monicPolynomial x.1).Separable} := by
  obtain ⟨hz,hi⟩ := divisor_ne_zero.mp hx.1
  have ht : Function.Injective (fun i ↦ t + X i) := fun _ _ h ↦ hi (add_left_cancel h)
  refine ⟨(labelled_membership _).mpr ⟨regular_multiplicity hk ht,?_,?_⟩,
    (labelled_simple _).mpr ht⟩
  · rw [eval_rootPolynomial,Finset.prod_ne_zero_iff]
    intro i _
    simpa using hz i
  · have h := similar_tie (p := (X,0)) (by omega) (regular_multiplicity hk hi) one_ne_zero t
    simpa [similar] using (not_congr h).mpr hx.2

theorem origin_segment (hk : 2 ≤ k) {x : JointPoint k}
    (hx : x ∈ {x ∈ oneRayDomain k | (monicPolynomial x.1).Separable}) :
    ∃ S ⊆ {x ∈ oneRayDomain k | (monicPolynomial x.1).Separable},
      IsPreconnected S ∧ x ∈ S ∧ (S ∩ (fun a ↦ (a,(0:ℂ))) ''
        (coefficientsOfRoots '' oneRayRoots k)).Nonempty := by
  obtain ⟨⟨Y,t⟩,rfl⟩ := joint_surjective k x
  obtain ⟨hm,ht,hn⟩ := (labelled_membership _).mp hx.1
  have hi := (labelled_simple _).mp hx.2
  let X := fun i ↦ Y i - t
  have hX : X ∈ oneRayRoots k := by
    refine ⟨divisor_ne_zero.mpr ⟨?_,fun i j h ↦ hi (sub_left_inj.mp h)⟩,?_⟩
    · intro i
      rw [eval_rootPolynomial,Finset.prod_ne_zero_iff] at ht
      exact sub_ne_zero.mpr (sub_ne_zero.mp (ht i (Finset.mem_univ i))).symm
    · have h := similar_tie (p := (Y,t)) (by omega) hm one_ne_zero (-t)
      simpa [similar,X,sub_eq_neg_add] using (not_congr h).mpr hn
  let F := fun u : ℂ ↦ jointOfRoots ((fun i ↦ u + X i),u)
  have hc : Continuous F := (continuous_iff_continuousAt.mpr
    (fun x : JointPoint k ↦ (analyticAt_jointOfRoots x).continuousAt)).comp
      (show Continuous (fun u : ℂ ↦ ((fun i ↦ u + X i),u)) by fun_prop)
  refine ⟨F '' univ,?_,isPreconnected_univ.image F hc.continuousOn,?_,?_⟩
  · rintro _ ⟨u,_,rfl⟩
    exact labelled_origin_mem hk hX u
  · exact ⟨t,mem_univ _,by simp [F,X]⟩
  · refine ⟨F 0,mem_image_of_mem _ (mem_univ _),_,mem_image_of_mem _ hX,?_⟩
    simp [F,jointOfRoots]

theorem joint_connected_of_ties (hk : 2 ≤ k)
    (htie : IsPreconnected (coefficientsOfRoots '' normalizedTies k)) :
    IsPreconnected {x ∈ oneRayDomain k | (monicPolynomial x.1).Separable} := by
  let B := (fun a ↦ (a,(0:ℂ))) '' (coefficientsOfRoots '' oneRayRoots k)
  have hb : IsPreconnected B := (simple_origin_connected hk htie).image _
    (continuous_id.prodMk continuous_const).continuousOn
  have hb' : B ⊆ {x ∈ oneRayDomain k | (monicPolynomial x.1).Separable} := by
    rintro _ ⟨_,⟨X,hx,rfl⟩,rfl⟩
    simpa [jointOfRoots] using labelled_origin_mem hk hx 0
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  obtain ⟨S,hs,hS,hx',z,hz,hz'⟩ := origin_segment hk hx
  obtain ⟨T,ht,hT,hy',w,hw,hw'⟩ := origin_segment hk hy
  exact ⟨S ∪ B ∪ T,union_subset (union_subset hs hb') ht,
    Or.inl (Or.inl hx'),Or.inr hy',
    (hS.union z hz hz' hb).union w (Or.inr hw') hw hT⟩

end HeunSpectralTrees.Selection
