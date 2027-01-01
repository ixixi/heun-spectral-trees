module

public import HeunSpectralTrees.LowRadial.HullProjection

@[expose] public section

/-! # Supporting circles for compact families of curves -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {z : ℂ}

theorem outside_disk (h : z ∉ convexHull ℝ (range X)) :
    ∃ c : ℂ, ∀ j, ‖X j - c‖ < ‖z - c‖ := by
  obtain ⟨n,hn,hp⟩ := outside_projection h
  let M := ∑ j, ‖X j-z‖^2
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hn' := sq_pos_of_pos (norm_pos_iff.mpr hn)
  let R := (M+1)/‖n‖^2
  have hR : 0 < R := by unfold R; positivity
  have he : R * ‖n‖^2 = M+1 := div_mul_cancel₀ _ hn'.ne'
  refine ⟨z-R • n,fun j => ?_⟩
  have hb : ‖X j-z‖^2 ≤ M :=
    Finset.single_le_sum (f := fun i => ‖X i-z‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
  rw [show X j - (z-R • n) = R • n + (X j-z) by abel,sub_sub_cancel]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [norm_add_sq_real,real_inner_smul_left]
  have hr := mul_le_mul_of_nonneg_left (hp j) hR.le
  linarith

def axisUnion (γ : Fin (k+1) → ℝ → ℂ) :=
  ⋃ j, (γ j) '' Icc (0:ℝ) 1

theorem mem_axisUnion (γ : Fin (k+1) → ℝ → ℂ) (j : Fin (k+1))
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : γ j s ∈ axisUnion γ :=
  mem_iUnion.mpr ⟨j,s,hs,rfl⟩

theorem compact_axisUnion {γ : Fin (k+1) → ℝ → ℂ}
    (h : ∀ j, ContinuousOn (γ j) (Icc 0 1)) : IsCompact (axisUnion γ) :=
  isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn (h j)

theorem support_ineq {c p q : ℂ} (h : ‖q-c‖ ≤ ‖p-c‖) :
    ‖p-q‖^2 ≤ 2 * ⟪p-c,p-q⟫ := by
  have he : ‖q-c‖^2 ≤ ‖p-c‖^2 := pow_le_pow_left₀ (norm_nonneg _) h _
  rw [show q-c = (p-c)-(p-q) by abel,norm_sub_sq_real] at he
  linarith

theorem circle_contact {γ : Fin (k+1) → ℝ → ℂ}
    (hc : ∀ j, ContinuousOn (γ j) (Icc 0 1))
    (hapex : ∀ n : ℂ, n ≠ 0 → ∃ q ∈ axisUnion γ, 0 < ⟪n,q⟫)
    (h : ¬axisUnion γ ⊆ convexHull ℝ (range X)) :
    ∃ c p : ℂ, c ≠ p ∧ p ≠ 0 ∧ (∀ i, p ≠ X i) ∧ p ∈ axisUnion γ ∧
      (∀ q ∈ axisUnion γ, ‖q-c‖ ≤ ‖p-c‖) := by
  obtain ⟨z,hz,hn⟩ := not_subset.mp h
  obtain ⟨c,hd⟩ := outside_disk hn
  obtain ⟨p,hp,hm⟩ := (compact_axisUnion hc).exists_isMaxOn ⟨z,hz⟩
    (f := fun w => ‖w-c‖) (by fun_prop)
  have hx (j) : ‖X j-c‖ < ‖p-c‖ := (hd j).trans_le (hm hz)
  have he : c ≠ p := Ne.symm (sub_ne_zero.mp (norm_pos_iff.mp
    ((norm_nonneg _).trans_lt (hx 0))))
  have h0 : p ≠ 0 := by
    intro he'
    obtain ⟨q,hq,hq'⟩ := hapex (p-c) (sub_ne_zero.mpr he.symm)
    have hs := support_ineq (show ‖q-c‖ ≤ ‖p-c‖ from hm hq)
    rw [inner_sub_right,he',inner_zero_right] at hs
    rw [he'] at hq'
    linarith [sq_nonneg ‖(0:ℂ)-q‖]
  refine ⟨c,p,he,h0,fun j h' => (hx j).ne (by rw [h']),hp,fun _ hq => hm hq⟩

end
end HeunSpectralTrees.LowRadial
