module

public import HeunSpectralTrees.LowRadial.AccumulatedAngles

@[expose] public section

/-! # The prescribed ends for linear interpolation of the axial lengths -/

namespace HeunSpectralTrees.LowRadial
open Set Geometry Selection HeunSpectralTrees.Finite Real LowContact.Motion LowContact.Hull
noncomputable section

variable {k : ℕ} {ℓ : Fin (k+1) → ℝ} {t : ℝ}

def pathWidth (ℓ : Fin (k+1) → ℝ) (t : ℝ) (i : Fin (k+1)) :=
  2 * (lengthScale ℓ t * (((1-t)+t*ℓ i)*sin (π/k)))

def pathEnd (ℓ : Fin (k+1) → ℝ) (t : ℝ) := assignedEnd (pathWidth ℓ t)

theorem pathWidth_pos (hk : 2 ≤ k) (hℓ : ∀ i, 0 < ℓ i) (ht : t ∈ unit) (i) :
    0 < pathWidth ℓ t i :=
  mul_pos two_pos (mul_pos (lengthScale_pos hk hℓ ht)
    (mul_pos (interpolation_pos hℓ ht i) (tip_sine hk)))

theorem pathWidth_total (hk : 2 ≤ k) (hℓ : ∀ i, 0 < ℓ i) (ht : t ∈ unit) :
    ∑ i, pathWidth ℓ t i = 2*π := by
  unfold pathWidth
  rw [← Finset.mul_sum,← Finset.mul_sum]
  exact congrArg (fun x : ℝ => 2*x) (div_mul_cancel₀ π (heightSum_pos hk hℓ ht).ne')

theorem pathEnd_sorted (hk : 2 ≤ k) (hℓ : ∀ i, 0 < ℓ i) (ht : t ∈ unit) :
    SortedEnds (pathEnd ℓ t) :=
  assigned_sorted (pathWidth_pos hk hℓ ht) (pathWidth_total hk hℓ ht)

theorem pathEnd_continuous (hk : 2 ≤ k) (hℓ : ∀ i, 0 < ℓ i) :
    ContinuousOn (pathEnd ℓ) unit := by
  apply continuousOn_pi.mpr
  intro i
  have hc := lengthScale_continuous hk hℓ
  unfold pathEnd assignedEnd beforeAngle pathWidth
  apply continuous_phase.comp_continuousOn
  exact continuousOn_finsetSum _ (fun j _ => continuousOn_const.mul
    (hc.mul (by fun_prop)))

theorem pathWidth_small (hk : 2 ≤ k) (hℓ : ∀ i, 0 < ℓ i) (ht : t ∈ unit)
    (i : Fin (k+1)) : pathWidth ℓ t i < 2*π := by
  have hj : Fin.last k ≠ 0 := by
    intro e
    have := congrArg Fin.val e
    simp only [Fin.val_last,Fin.val_zero] at this
    omega
  obtain ⟨j,hn⟩ : ∃ j : Fin (k+1), j ≠ i := by
    by_cases hi : i = 0
    · exact ⟨Fin.last k,hi.symm ▸ hj⟩
    exact ⟨0,Ne.symm hi⟩
  have hp : 0 < ∑ j ∈ Finset.univ.erase i, pathWidth ℓ t j :=
    Finset.sum_pos (fun j _ => pathWidth_pos hk hℓ ht j)
      ⟨j,Finset.mem_erase.mpr ⟨hn,Finset.mem_univ j⟩⟩
  rw [← pathWidth_total hk hℓ ht,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact lt_add_of_pos_right _ hp

end
end HeunSpectralTrees.LowRadial
