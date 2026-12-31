module

public import HeunSpectralTrees.Selection.ChartPath

/-!
# Uniform segment bounds give a limit at a puncture
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Set Complex

namespace HeunSpectralTrees.Selection

variable {x y z : ℂ} {r : ℝ}

theorem punctured_bridge (hx : x ∈ ball z r) (hx' : x ≠ z)
    (hy : y ∈ ball z r) (hy' : y ≠ z) :
    ∃ u ∈ ball z r, z ∉ segment ℝ x u ∧ z ∉ segment ℝ y u := by
  by_cases hz : z ∈ segment ℝ x y
  · let u := z + I*(z-x)
    have hu : u ∈ ball z r := by
      rw [mem_ball,dist_eq_norm,show u-z = I*(z-x) by unfold u; ring,
        norm_mul,norm_I,one_mul,← dist_eq_norm,dist_comm]
      exact hx
    have hzx : z-x ≠ 0 := sub_ne_zero.mpr hx'.symm
    have hzy : z-y ≠ 0 := sub_ne_zero.mpr hy'.symm
    have hno (c : ℝ) : c • (z-x) ≠ u-z := by
      intro h
      rw [real_smul,show u-z = I*(z-x) by unfold u; ring] at h
      have he := congrArg Complex.im (mul_right_cancel₀ hzx h)
      simp at he
    refine ⟨u,hu,?_,?_⟩
    · intro h
      obtain ⟨c,_,hc⟩ := (sameRay_of_mem_segment h).exists_nonneg_left hzx
      exact hno c hc
    · intro h
      obtain ⟨c,_,hc⟩ := (sameRay_of_mem_segment hz).exists_nonneg_left hzx
      obtain ⟨b,_,hb⟩ := (sameRay_of_mem_segment h).exists_nonneg_left hzy
      exact hno (-(b*c)) (by rw [neg_smul,mul_smul,hc,← smul_neg,neg_sub,hb])
  · exact ⟨y,hy,hz,by simpa using hy'.symm⟩

theorem punctured_limit {H : ℂ → ℝ}
    (hl : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ ball z r, ∀ y ∈ ball z r, z ∉ segment ℝ x y → dist (H x) (H y) < ε) :
    Tendsto H (𝓝[≠] z) (𝓝 (limUnder (𝓝[≠] z) H)) := by
  apply Cauchy.le_nhds_lim
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε hε
  obtain ⟨r,hr,h⟩ := hl (ε/2) (half_pos hε)
  have hb : ball z r ∩ {z}ᶜ ∈ 𝓝[≠] z :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
  refine ⟨_,image_mem_map (m := H) hb,?_⟩
  rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩ _ ⟨y,⟨hy,hy'⟩,rfl⟩
  obtain ⟨u,hu,h₁,h₂⟩ := punctured_bridge hx hx' hy hy'
  exact (dist_triangle_right _ _ (H u)).trans_lt
    ((add_lt_add (h x hx u hu h₁) (h y hy u hu h₂)).trans_eq (add_halves ε))

end HeunSpectralTrees.Selection
