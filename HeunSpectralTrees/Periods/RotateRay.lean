module

public import HeunSpectralTrees.Periods.Rotated

/-! # Covariance of shortest rays and spectral trees under rotations -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Geometry Polynomial MeasureTheory Filter Set

variable {k : ℕ} {b t : ℂ} {Q : ℂ[X]}

theorem rotation_ray (d : Q.natDegree = k+1) (h : ‖b‖ = 1) {γ : ℝ → ℂ}
    (hg : IsShortestRay k Q t γ) :
    IsShortestRay k (Q.scaleRoots b) (b*t) (fun s => b*γ s) := by
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (h ▸ one_ne_zero)
  have hd : (Q.scaleRoots b).natDegree = k+1 := by rw [natDegree_scaleRoots,d]
  refine ⟨fun s hs => by simp only [hg.1 s hs],continuous_const.mul hg.2.1,?_,?_⟩
  · intro r s hr hs
    rw [← hg.2.2.1 _ _ hr hs]
    apply rotation_distance d h
    · rintro z (rfl : z = γ s)
      exact rfl
    · rintro z (rfl : z = b*γ s)
      exact inv_mul_cancel_left₀ hb _
  · filter_upwards [hg.2.2.2] with L hL
    have hl := rotation_level d h t L
    have hl' := rotation_level hd (by rw [norm_inv,h,inv_one] : ‖b⁻¹‖ = 1) (b*t) L
    rw [← scaleRoots_mul,mul_inv_cancel₀ hb,scaleRoots_one,inv_mul_cancel_left₀ hb] at hl'
    rw [rotation_distance d h t t hl hl']
    exact hl hL

theorem rotation_tree_subset (d : Q.natDegree = k+1) (h : ‖b‖ = 1) :
    MapsTo (b * ·) (spectralTree k Q) (spectralTree k (Q.scaleRoots b)) := by
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (h ▸ one_ne_zero)
  intro z hz
  rcases hz with hz|⟨hz,γ,δ,hγ,hδ,hne⟩
  · left
    rw [Finset.mem_coe,Multiset.mem_toFinset,roots_scaleRoots Q (isUnit_iff_ne_zero.mpr hb)]
    exact Multiset.mem_map.mpr ⟨z,Multiset.mem_toFinset.mp hz,rfl⟩
  · right
    refine ⟨?_,_,_,rotation_ray d h hγ,rotation_ray d h hδ,?_⟩
    · rw [scaleRoots_eval_mul]
      exact mul_ne_zero (pow_ne_zero _ hb) hz
    · intro e
      exact hne (funext fun s => mul_left_cancel₀ hb (congrFun e s))

theorem rotation_tree (d : Q.natDegree = k+1) (h : ‖b‖ = 1) :
    spectralTree k (Q.scaleRoots b) = (b * ·) '' spectralTree k Q := by
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (h ▸ one_ne_zero)
  have hd : (Q.scaleRoots b).natDegree = k+1 := by rw [natDegree_scaleRoots,d]
  refine Subset.antisymm ?_ (image_subset_iff.mpr (rotation_tree_subset d h))
  intro z hz
  have hu := rotation_tree_subset hd (by rw [norm_inv,h,inv_one] : ‖b⁻¹‖ = 1) hz
  rw [← scaleRoots_mul,mul_inv_cancel₀ hb,scaleRoots_one] at hu
  exact ⟨b⁻¹*z,hu,mul_inv_cancel_left₀ hb _⟩

end HeunSpectralTrees.Periods
