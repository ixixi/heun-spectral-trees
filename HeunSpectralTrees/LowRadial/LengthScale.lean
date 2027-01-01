module

public import HeunSpectralTrees.LowRadial.PhysicalAxis

@[expose] public section

/-! # The common length multiplier is determined by the total height -/

namespace HeunSpectralTrees.LowRadial
open Set HeunSpectralTrees.Finite Real LowContact.Motion
noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}
    {ℓ : Fin (k+1) → ℝ} {t : ℝ}

def heightSum (ℓ : Fin (k+1) → ℝ) (t : ℝ) :=
  ∑ j, ((1-t)+t*ℓ j)*sin (π/k)

def lengthScale (ℓ : Fin (k+1) → ℝ) (t : ℝ) := π / heightSum ℓ t

theorem interpolation_pos (hℓ : ∀ i, 0 < ℓ i) (ht : t ∈ unit) (j : Fin (k+1)) :
    0 < (1-t)+t*ℓ j := by
  rcases ht.2.eq_or_lt with e|h
  · simpa [e] using hℓ j
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg ht.1 (hℓ j).le)

theorem heightSum_pos (hk : 2 ≤ k) (hℓ : ∀ i, 0 < ℓ i) (ht : t ∈ unit) :
    0 < heightSum ℓ t := by
  have hk' : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k from hk)
  exact Finset.sum_pos (fun i _ => mul_pos (interpolation_pos hℓ ht i)
    (sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos hk'))) Finset.univ_nonempty

theorem lengthScale_pos (hk : 2 ≤ k) (hℓ : ∀ i, 0 < ℓ i) (ht : t ∈ unit) :
    0 < lengthScale ℓ t := div_pos pi_pos (heightSum_pos hk hℓ ht)

theorem lengthScale_continuous (hk : 2 ≤ k) (hℓ : ∀ i, 0 < ℓ i) :
    ContinuousOn (lengthScale ℓ) unit :=
  continuousOn_const.div (show ContinuousOn (heightSum ℓ) unit by unfold heightSum;fun_prop)
    (fun t ht => (heightSum_pos hk hℓ ht).ne')

theorem lengthScale_eq (h : Fan X Γ) (hℓ : ∀ i, 0 < ℓ i) (ht : t ∈ unit)
    {r : ℝ} (he : ∀ i, lengths Γ i = r * ((1-t)+t*ℓ i)) : lengthScale ℓ t = r := by
  apply (div_eq_iff (heightSum_pos h.order hℓ ht).ne').mpr
  nth_rw 1 [← h.total_height]
  unfold heightSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [he i,mul_assoc]

end
end HeunSpectralTrees.LowRadial
