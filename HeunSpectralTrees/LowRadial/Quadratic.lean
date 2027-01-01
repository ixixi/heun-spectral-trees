module

public import HeunSpectralTrees.LowRadial.Tangent
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

/-! # Uniform quadratic control along a compact axis -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section

variable {γ : ℝ → ℂ} {c n p : ℂ}

theorem global_quadratic (hc : ContinuousOn γ (Icc 0 1))
    (hm : ∀ s ∈ Icc (0:ℝ) 1, ‖γ s-c‖ ≤ ‖p-c‖)
    (ha : ∀ s ∈ Icc (0:ℝ) 1, γ s = p → s ∈ Ioo (0:ℝ) 1 ∧
      AnalyticAt ℝ γ s ∧ deriv γ s ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) 1,
      |⟪p-c,p-γ s⟫| ≤ C * ‖p-γ s‖^2 := by
  let P (S : Set ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ S,
    |⟪p-c,p-γ s⟫| ≤ C * ‖p-γ s‖^2
  refine (isCompact_Icc (a := (0:ℝ)) (b := 1)).induction_on (p := P)
    ⟨0,le_rfl,by simp⟩ ?_ ?_ ?_
  · rintro S T hst ⟨C,hC,h⟩
    exact ⟨C,hC,fun s hs => h s (hst hs)⟩
  · rintro S T ⟨C,hC,h⟩ ⟨D,_,h'⟩
    refine ⟨max C D,le_max_of_le_left hC,fun s hs => ?_⟩
    rcases hs with hs|hs
    · exact (h s hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · exact (h' s hs).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  intro t ht
  by_cases he : γ t = p
  · obtain ⟨hi,h₁,h₂⟩ := ha t ht he
    subst p
    obtain ⟨C,hC,h⟩ := normal_quadratic h₁ h₂
      (support_tangent hi h₁.differentiableAt hm)
    exact ⟨_,mem_nhdsWithin_of_mem_nhds h, C,hC,fun _ hs => hs⟩
  · let f (s : ℝ) := |⟪p-c,p-γ s⟫| / ‖p-γ s‖^2
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
    have hu : ContinuousWithinAt (fun s => p-γ s) (Icc 0 1) t :=
      continuousWithinAt_const.sub (hc _ ht)
    have hf : ContinuousWithinAt f (Icc 0 1) t :=
      (continuousWithinAt_const.inner (𝕜 := ℝ) hu).abs.div (hu.norm.pow 2) (pow_ne_zero _ hn)
    have hh : ∀ᶠ s in 𝓝[Icc (0:ℝ) 1] t, |⟪p-c,p-γ s⟫| ≤ (f t+1)*‖p-γ s‖^2 := by
      filter_upwards [hf.eventually (gt_mem_nhds (lt_add_one _)),
        hu.norm.eventually_ne hn] with s hs hs'
      exact (div_le_iff₀ (sq_pos_of_ne_zero hs')).mp (show f s ≤ _ from hs.le)
    exact ⟨_,hh,f t+1,by unfold f; positivity, fun _ hs => hs⟩

end
end HeunSpectralTrees.LowRadial
