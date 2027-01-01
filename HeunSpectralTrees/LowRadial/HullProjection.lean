module

public import HeunSpectralTrees.LowRadial.TipGap
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # Positive projections and the interior of the convex hull -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {z : ℂ}

theorem outside_projection (h : z ∉ convexHull ℝ (range X)) :
    ∃ n : ℂ, n ≠ 0 ∧ ∀ j, ⟪n,X j - z⟫ ≤ -‖n‖^2 := by
  have hn : (convexHull ℝ (range X)).Nonempty :=
    ⟨X 0,subset_convexHull ℝ _ (mem_range_self 0)⟩
  have hc := (finite_range X).isCompact_convexHull ℝ
  have hv := convex_convexHull ℝ (range X)
  obtain ⟨w,hw,he⟩ := exists_norm_eq_iInf_of_complete_convex hn hc.isComplete hv z
  refine ⟨z-w,sub_ne_zero.mpr (fun e => h (e.symm ▸ hw)),fun j => ?_⟩
  have ht := (norm_eq_iInf_iff_real_inner_le_zero hv hw).mp he (X j)
    (subset_convexHull ℝ _ (mem_range_self j))
  rw [show X j-z = (X j-w)-(z-w) by abel,inner_sub_right,real_inner_self_eq_norm_sq]
  linarith

theorem tips_interior (hp : PositiveTips X) :
    (0:ℂ) ∈ interior (convexHull ℝ (range X)) := by
  let S := {p : ℂ × ℂ | ∃ j, 0 < ⟪p.2,X j-p.1⟫}
  have ho : IsOpen S := by
    unfold S
    rw [ofPred_exists]
    exact isOpen_iUnion fun i => isOpen_lt continuous_const (by fun_prop)
  have h : ({0} : Set ℂ) ×ˢ sphere 0 1 ⊆ S := by
    rintro ⟨z,n⟩ ⟨he,hn⟩
    change z = 0 at he
    have hu := mem_sphere_zero_iff_norm.mp (show n ∈ sphere 0 1 from hn)
    have hne : n ≠ 0 := norm_ne_zero_iff.mp (by rw [hu];norm_num)
    simpa [S,he] using hp n hne
  obtain ⟨U,V,hU,_,hu,hv,hUV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere 0 1) ho h
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU.mem_nhds
    (hu (mem_singleton _))) ?_)
  intro z hz
  by_contra h'
  obtain ⟨n,hn,hn'⟩ := outside_projection h'
  have hnorm := norm_pos_iff.mpr hn
  have hmem : ‖n‖⁻¹ • n ∈ sphere (0:ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hnorm.ne']
  obtain ⟨j,hj⟩ := hUV (show (z,‖n‖⁻¹ • n) ∈ U ×ˢ V from ⟨hz,hv hmem⟩)
  rw [real_inner_smul_left] at hj
  exact (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hnorm).le
    ((hn' j).trans (neg_nonpos.mpr (sq_nonneg _)))).not_gt hj

theorem positive_of_interior (hi : (0:ℂ) ∈ interior (convexHull ℝ (range X))) :
    PositiveTips X := by
  intro n hn
  by_contra! hp
  have hl : IsLinearMap ℝ (fun z : ℂ => ⟪n,z⟫) :=
    ⟨fun _ _ => inner_add_right _ _ _,fun _ _ => real_inner_smul_right _ _ _⟩
  have hsub : convexHull ℝ (range X) ⊆ {z | ⟪n,z⟫ ≤ 0} :=
    convexHull_min (range_subset_iff.mpr hp) (convex_halfSpace_le hl _)
  have ht : Tendsto (fun t : ℝ => t • n) (𝓝[>] 0) (𝓝 0) := by
    have hb : ContinuousAt (fun t : ℝ => t • n) 0 := by fun_prop
    simpa using (hb.continuousWithinAt (s := Ioi (0:ℝ))).tendsto
  obtain ⟨t,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (mem_interior_iff_mem_nhds.mp hi))).exists
  have hle : ⟪n,t • n⟫ ≤ 0 := hsub h₂
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq] at hle
  exact hle.not_gt (mul_pos h₁ (sq_pos_of_pos (norm_pos_iff.mpr hn)))

end
end HeunSpectralTrees.LowRadial
