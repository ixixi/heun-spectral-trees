module

public import HeunSpectralTrees.LowRadial.DepartureIndex

@[expose] public section

/-! # A complete family in terminal order is a fan in departure order -/

namespace HeunSpectralTrees.LowRadial
open Set Filter Topology Geometry Selection HeunSpectralTrees.Finite Real
noncomputable section

variable {k : ℕ} {X A : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}

def SortedEnds (A : Fin (k+1) → ℂ) : Prop :=
  ∃ θ : Fin (k+1) → ℝ, θ 0 = 0 ∧ StrictMono θ ∧ ∀ i, θ i < 2*π ∧ A i = phase (θ i)

theorem SortedEnds.injective (h : SortedEnds A) : Function.Injective A := by
  obtain ⟨θ,h₀,hθ,he⟩ := h
  have hh {i j} (h : i < j) : A i ≠ A j := by
    rw [(he i).2,(he j).2]
    exact (phase_gap_ne ⟨sub_pos.mpr (hθ h),(sub_lt_iff_lt_add).mpr
      ((he j).1.trans_le (le_add_of_nonneg_right (h₀ ▸ hθ.monotone (Fin.zero_le i))))⟩).symm
  intro i j he'
  exact le_antisymm (le_of_not_gt fun h => hh h he'.symm) (le_of_not_gt fun h => hh h he')

theorem SortedEnds.one (h : SortedEnds A) : A 0 = 1 := by
  obtain ⟨θ,h₀,_,he⟩ := h
  simp [(he 0).2,h₀,phase]

theorem SortedEnds.unit_norm (h : SortedEnds A) (i) : ‖A i‖ = 1 := by
  obtain ⟨θ,_,_,he⟩ := h
  rw [(he i).2,phase_one]

theorem fan_from_ends (hk : 2 ≤ k) (hx : X ∈ normalizedTies k)
    (hr : ∀ i, RayAt (X,(0:ℂ)) (Γ i)) (he : ∀ i, terminalCoefficient (Γ i) = A i)
    (hs : SortedEnds A) : Fan X Γ := by
  have hi : Function.Injective Γ := by
    intro i j e
    apply hs.injective
    rw [← he,← he,e]
  obtain ⟨f,a,b,hf,hz,hb⟩ := departure_labels hk hx hr hi
  have hm := WidthClosure.regular hk hx
  have hd := natDegree_rootPolynomial X
  have hQ := monic_rootPolynomial X
  have hkp : 0 < k := by omega
  obtain ⟨θ,h₀,hθ,hA⟩ := hs
  have ht (i) : phase (b i) = phase (θ i) := by
    rw [(hb i).terminal (hr i) hkp hd hQ hm,terminalDirection,he,(hA i).2,unitDirection,phase_one]
    simp
  have hu (i j) (h : f i < f j) : b j - b i ∈ Ioo 0 (2*π) := by
    apply (hb j).order (hb i) (hr j) (hr i) hkp hd hQ hm
    have hp : 0 < step k := by unfold step;positivity
    have ht : (↑(f i).val:ℝ) < (f j).val := by exact_mod_cast (show (f i).val < (f j).val from h)
    have hb' : (↑(f j).val:ℝ) < k+1 := by exact_mod_cast (f j).isLt
    have he' : ((k:ℝ)+1) * step k = 2*π := by unfold step;field_simp
    exact ⟨by linarith [mul_lt_mul_of_pos_right ht hp],
      by linarith [mul_lt_mul_of_pos_right hb' hp,
        mul_nonneg (Nat.cast_nonneg (f i).val : (0:ℝ) ≤ _) hp.le]⟩
  have he' (i) : b i - b 0 = θ i := by
    by_cases hz' : i = 0
    · rw [hz',h₀,sub_self]
    have h : f 0 < f i := by rw [hz];exact lt_of_le_of_ne (Fin.zero_le _) (hz ▸ hf.ne (Ne.symm hz'))
    apply phase_inj_of_Ioo (hu _ _ h) ⟨by rw [← h₀];exact hθ (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hz')),
      (hA _).1⟩
    rw [phase_sub,ht,ht,h₀]
    simp [show phase 0 = 1 by simp [phase]]
  have hmono : StrictMono f := by
    intro i j hij
    refine lt_of_le_of_ne (le_of_not_gt ?_) (hf.ne hij.ne)
    intro h
    linarith [(hu _ _ h).1,hθ hij,he' i,he' j]
  rw [hmono.eq_id] at hb
  exact ⟨hk,hm,divisor_nonroot hx.1,hr,a,fun i => (hb i).initial⟩

end
end HeunSpectralTrees.LowRadial
