module

public import HeunSpectralTrees.Finite.LowEdge

@[expose] public section

/-! # Changes of phase at positive and negative roots -/

namespace HeunSpectralTrees.Finite.Low

open Complex Filter Set Topology
open scoped Real

noncomputable section

theorem vertical_limit (t : ℝ) :
    Tendsto (fun A : ℝ => (t:ℂ)+A*I) (𝓝[>] 0) (𝓝 (t:ℂ)) := by
  have h : Continuous (fun A : ℝ => (t:ℂ)+A*I) := by fun_prop
  simpa using (h.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))).tendsto

theorem affine_limit (t X : ℝ) :
    Tendsto (fun A : ℝ => 1-((t:ℂ)+A*I)/X) (𝓝[>] 0) (𝓝 ((1-t/X:ℝ):ℂ)) := by
  rw [ofReal_sub,ofReal_one,ofReal_div]
  exact ((vertical_limit t).div_const (X:ℂ)).const_sub 1

theorem negative_origin (k : ℕ) {t : ℝ} (ht : t < 0) :
    Tendsto (fun A : ℝ => ((t:ℂ)+A*I) ^ (((k:ℝ)⁻¹-1:ℝ):ℂ))
      (𝓝[>] 0) (𝓝 (-phase k 1 * ((|t| ^ ((k:ℝ)⁻¹-1) : ℝ):ℂ))) := by
  have he : exp (π*I*(((k:ℝ)⁻¹-1:ℝ):ℂ)) = -phase k 1 := by
    rw [show (π:ℂ)*I*(((k:ℝ)⁻¹-1:ℝ):ℂ) =
        (((1:ℤ):ℝ)*angle k:ℝ)*I - π*I by
        unfold angle
        push_cast
        simp only [div_eq_mul_inv]
        ring, exp_sub, exp_pi_mul_I]
    simp only [phase,div_neg,div_one]
  rw [← he]
  apply edge_upper ht (vertical_limit t)
  filter_upwards [eventually_mem_nhdsWithin] with A hA
  simpa using (le_of_lt (mem_Ioi.mp hA))

theorem positive_factor (k : ℕ) {t X : ℝ} (ht : 0 < t) (hX : X ≠ 0) (hne : t ≠ X) :
    Tendsto (fun A : ℝ => (1-((t:ℂ)+A*I)/X) ^ ((-(k:ℝ)⁻¹:ℝ):ℂ))
      (𝓝[>] 0) (𝓝 ((if 0 < X ∧ X < t then phase k 1 else 1) *
        ((|1-t/X| ^ (-(k:ℝ)⁻¹):ℝ):ℂ))) := by
  split_ifs with h
  · have he : exp (-(π*I)*((-(k:ℝ)⁻¹:ℝ):ℂ)) = phase k 1 := by
      unfold phase angle
      congr 1
      push_cast
      simp only [div_eq_mul_inv]
      ring
    rw [← he]
    apply edge_lower (sub_neg.mpr ((one_lt_div h.1).mpr h.2)) (affine_limit t X)
    filter_upwards [eventually_mem_nhdsWithin] with A hA
    simpa [div_ofReal_im] using div_pos (mem_Ioi.mp hA) h.1
  · rw [one_mul]
    apply edge_positive _ (affine_limit t X)
    apply sub_pos.mpr
    rcases hX.lt_or_gt with h₁ | h₁
    · exact (div_neg_of_pos_of_neg ht h₁).trans zero_lt_one
    exact (div_lt_one h₁).mpr (lt_of_le_of_ne (le_of_not_gt (fun h₂ => h ⟨h₁,h₂⟩)) hne)

theorem negative_factor (k : ℕ) {t X : ℝ} (ht : t < 0) (hX : X ≠ 0) (hne : t ≠ X) :
    Tendsto (fun A : ℝ => (1-((t:ℂ)+A*I)/X) ^ ((-(k:ℝ)⁻¹:ℝ):ℂ))
      (𝓝[>] 0) (𝓝 ((if X < 0 ∧ -X < -t then phase k (-1) else 1) *
        ((|1-t/X| ^ (-(k:ℝ)⁻¹):ℝ):ℂ))) := by
  split_ifs with h
  · have he : exp (π*I*((-(k:ℝ)⁻¹:ℝ):ℂ)) = phase k (-1) := by
      unfold phase angle
      congr 1
      push_cast
      simp only [div_eq_mul_inv]
      ring
    rw [← he]
    apply edge_upper (sub_neg.mpr ((one_lt_div_of_neg h.1).mpr (neg_lt_neg_iff.mp h.2)))
      (affine_limit t X)
    filter_upwards [eventually_mem_nhdsWithin] with A hA
    simpa [div_ofReal_im] using (div_neg_of_pos_of_neg (mem_Ioi.mp hA) h.1).le
  · rw [one_mul]
    apply edge_positive _ (affine_limit t X)
    apply sub_pos.mpr
    rcases hX.lt_or_gt with h₁ | h₁
    · exact (div_lt_one_of_neg h₁).mpr
        (lt_of_le_of_ne (le_of_not_gt (fun h₂ => h ⟨h₁,neg_lt_neg h₂⟩)) hne.symm)
    exact (div_neg_of_neg_of_pos ht h₁).trans zero_lt_one

end
end HeunSpectralTrees.Finite.Low
