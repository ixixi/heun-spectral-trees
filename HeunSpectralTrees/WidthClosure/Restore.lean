module

public import HeunSpectralTrees.WidthClosure.MarkedLimit

/-! # A full collection of seams forces nonzero and pairwise distinct roots -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection Metric

variable {k : ℕ} {Y : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}

theorem full_seams (hk : 2 ≤ k) (hm : ∀ z, (rootPolynomial Y).rootMultiplicity z < k)
    (hr : ∀ i, RayAt (Y,(0:ℂ)) (Γ i)) (hi : Function.Injective Γ) :
    divisorProduct Y ≠ 0 ∧ Nat.card {γ // RayAt (Y,(0:ℂ)) γ} = k+1 := by
  have hk' : 0 < k := by omega
  have hd := natDegree_rootPolynomial Y
  have hQ := monic_rootPolynomial Y
  obtain ⟨_,hf,hc⟩ := all_shortestRay_count hk' hd hQ hm 0
  let f : Fin (k+1) → {γ // RayAt (Y,(0:ℂ)) γ} := fun i => ⟨Γ i,hr i⟩
  have hfi : Function.Injective f := fun _ _ h => hi (congrArg Subtype.val h)
  have hl := Nat.card_le_card_of_injective f hfi
  rw [Nat.card_fin] at hl
  change Nat.card {γ // RayAt (Y,(0:ℂ)) γ} ≤ k+1 - (rootPolynomial Y).rootMultiplicity 0 at hc
  have h₀ : (rootPolynomial Y).rootMultiplicity 0 = 0 := by omega
  have he : (rootPolynomial Y).eval 0 ≠ 0 :=
    fun h => hQ.ne_zero (Polynomial.rootMultiplicity_eq_zero_iff.mp h₀ h)
  have hy (i) : (rootPolynomial Y).eval (Y i) = 0 := by
    rw [eval_rootPolynomial]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hn (i) : Y i ≠ 0 := fun h => he (h ▸ hy i)
  refine ⟨divisor_ne_zero.mpr ⟨hn,?_⟩,by omega⟩
  intro i j hij
  have hmem : Y i ∈ rayComplement Γ := by
    rintro l ⟨s,h⟩
    rcases le_or_gt s 0 with hs|hs
    · exact hn i (h.symm.trans ((hr l).1 _ hs))
    have hh := ((hr l).regular hk' hd hm hs).2
    rw [h] at hh
    exact hh (hy i)
  have hu := unique_sector_root hr hi hk' hm he (by simp) hmem
  have hh := mem_connectedComponentIn hmem
  exact hu.unique hh (show Y j ∈ connectedComponentIn (rayComplement Γ) (Y i) by rwa [← hij])

end HeunSpectralTrees.WidthClosure
