module

public import HeunSpectralTrees.Selection.JointWinner

/-!
# Adjacency at a normalized full tie
-/

@[expose] public noncomputable section

open Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {X Y : Fin (k+1) → ℂ}

theorem normalize_near {S T : Set (Fin (k+1) → ℂ)} (hk : 2 ≤ k)
    {f : (Fin (k+1) → ℂ) → ℂ} (hf : ContinuousAt f Y) (hn : f Y ≠ 0)
    (hy : Y ∈ closure S) (h : ∀ᶠ Z in 𝓝 Y, Z ∈ S → Z ∈ oneRayRoots k ∧
      f Z ∈ rayEnds Z ∧ (∀ b : ℂ, b ≠ 0 → b • Z ∈ T)) :
    (f Y)⁻¹ • Y ∈ closure (markedRoots k ∩ T) := by
  have ht : ContinuousAt (fun Z ↦ (f Z)⁻¹ • Z) Y := (hf.inv₀ hn).smul continuousAt_id
  apply mem_closure_iff_nhds.mpr
  intro U hu
  have hv : ∀ᶠ Z in 𝓝 Y, (f Z)⁻¹ • Z ∈ U := ht.preimage_mem_nhds hu
  obtain ⟨Z,⟨hzu,hz⟩,hz'⟩ := mem_closure_iff_nhds.mp hy _ (hv.and h)
  obtain ⟨hd,he,hC⟩ := hz hz'
  have hn' := inv_ne_zero (rayEnds_nonzero hk hd.1 he)
  exact ⟨_,hzu,⟨oneRayRoots_scale hk hd hn',mark_scale hk hd.1 he⟩,hC _ hn'⟩

theorem normalized_adjacent (hk : 2 ≤ k) (hy : Y ∈ normalizedTies k) :
    Y ∈ closure (markedRoots k) ∧
    ∃ S ⊆ oneRayRoots k, IsPreconnected S ∧ ∀ᶠ Z in 𝓝 Y, Z ∈ markedRoots k → Z ∈ S := by
  obtain ⟨hd,_,γ,hγ,hγ'⟩ := hy
  have hm := regular_multiplicity hk (divisor_ne_zero.mp hd).2
  have hdeg := natDegree_rootPolynomial Y
  have hQ := monic_rootPolynomial Y
  let I := {γ // RayAt (Y,(0:ℂ)) γ}
  have : Finite I := (shortestRay_count (by omega : 0 < k) hdeg hQ hm (divisor_nonroot hd)).2.1
  let := Fintype.ofFinite I
  let i : I := ⟨γ,hγ⟩
  obtain ⟨A,ha,hs,he,hexp,hv⟩ := marked_actions hk hd
  have hc (j : I) : ContinuousAt (fun Z ↦ Complex.exp (A Z j)) Y :=
    ((continuous_apply j).continuousAt.comp ha.continuousAt).cexp
  have hi : Complex.exp (A Y i) = 1 := (hexp i).trans hγ'
  constructor
  · have hh := normalize_near (S := {z | wins i (A z)}) (T := univ) hk
      (hc i) (Complex.exp_ne_zero _) (winner_closure ha hs he i)
    have h : (Complex.exp (A Y i))⁻¹ • Y ∈ closure (markedRoots k ∩ univ) := by
      apply hh
      filter_upwards [hv] with Z hz hw
      exact ⟨hz.1.mpr ⟨i,hw⟩,by rw [hz.2 i hw]; exact rfl,fun _ _ ↦ mem_univ _⟩
    simpa only [hi,inv_one,one_smul,inter_univ] using h
  · obtain ⟨S,hS,hcS,hch⟩ := winner_chamber ha hs (hv.mono fun _ h ↦ h.1) i
    have hnear : ∀ᶠ Z in 𝓝 Y, ∀ j : I, Complex.exp (A Z j) = 1 → j = i := by
      apply eventually_all.mpr
      intro j
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ _ ↦ hj
      have hn : Complex.exp (A Y j) ≠ 1 := by
        intro h
        have he' := (hexp j).symm.trans (h.trans hγ'.symm)
        exact hj (Subtype.ext (j.property.eq_of_terminal hγ (by omega) hdeg hQ hm
          (congrArg unitDirection he')))
      exact ((hc j).eventually_ne hn).mono fun _ hz e ↦ (hz e).elim
    refine ⟨S,hS,hcS,?_⟩
    filter_upwards [hv,hch,hnear] with Z hz hc' hn hz'
    obtain ⟨j,hj⟩ := hz.1.mp hz'.1
    have hmem := hz'.2
    rw [hz.2 j hj,mem_singleton_iff] at hmem
    exact hc' (by rwa [← hn j hmem.symm])

theorem component_at_tie (hk : 2 ≤ k) (hx : X ∈ oneRayRoots k) :
    ∃ Y ∈ normalizedTies k,
      Y ∈ closure (markedRoots k ∩ connectedComponentIn (oneRayRoots k) X) := by
  obtain ⟨Y,hy,hd,hn⟩ := full_tie hk hx
  let I := {γ // RayAt (Y,(0:ℂ)) γ}
  have : Finite I := (shortestRay_count (by omega : 0 < k) (natDegree_rootPolynomial Y)
    (monic_rootPolynomial Y) (regular_multiplicity hk (divisor_ne_zero.mp hd).2)
    (divisor_nonroot hd)).2.1
  let := Fintype.ofFinite I
  obtain ⟨A,ha,_,_,hexp,hv⟩ := marked_actions hk hd
  let S := fun i : I ↦ connectedComponentIn (oneRayRoots k) X ∩ {z | wins i (A z)}
  have hu : Y ∈ closure (⋃ i, S i) := by
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨Z,⟨hz,hz'⟩,hc⟩ := mem_closure_iff_nhds.mp hy _
      (((show ∀ᶠ Z in 𝓝 Y, Z ∈ U from hU)).and hv)
    obtain ⟨i,hi⟩ := hz'.1.mp (connectedComponentIn_subset _ _ hc)
    exact ⟨Z,hz,mem_iUnion.mpr ⟨i,hc,hi⟩⟩
  rw [closure_iUnion_of_finite] at hu
  obtain ⟨i,hi⟩ := mem_iUnion.mp hu
  have hi' : Complex.exp (A Y i) ∈ rayEnds Y := ⟨i.val,i.property,(hexp i).symm⟩
  refine ⟨_,normalize_tie hk hd hn hi',?_⟩
  have hc : ContinuousAt (fun Z ↦ Complex.exp (A Z i)) Y :=
    ((continuous_apply i).continuousAt.comp ha.continuousAt).cexp
  apply normalize_near hk hc (Complex.exp_ne_zero _) hi
  filter_upwards [hv] with Z hz hs
  exact ⟨connectedComponentIn_subset _ _ hs.1,by rw [hz.2 i hs.2]; exact rfl,
    fun _ h ↦ component_scale hk hs.1 h⟩

end HeunSpectralTrees.Selection
