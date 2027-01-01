module

public import HeunSpectralTrees.LowRadial.RegularEnds

@[expose] public section

/-! # A physical fan with arbitrary positive ratios of axial lengths -/

namespace HeunSpectralTrees.LowRadial
open Set Geometry Selection HeunSpectralTrees.Finite
open LowContact.Motion WidthClosure
noncomputable section

variable {k : ℕ}

theorem prescribed_ends (hk : 2 ≤ k) (ℓ : Fin (k+1) → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (t : ℝ) (ht : t ∈ unit) : ∃ X, Realizes (pathEnd ℓ) t X := by
  let A := unit.domRestrict (pathEnd ℓ)
  have hs (y : unit) : SortedEnds (A y) := pathEnd_sorted hk hℓ y.property
  let u : unit := ⟨0,by simp [unit]⟩
  have hcyc (i) : phase (pathWidth ℓ 0 0) * A u i = A u (i+1) := by
    rw [show pathWidth ℓ 0 0 = pathWidth ℓ 0 i by simp [pathWidth]]
    exact assigned_next (pathWidth_total hk hℓ u.property) i
  obtain ⟨X,hX⟩ := symmetric_realization hk (hs u) (phase_ne _) hcyc
  exact all_ends hk (pathEnd_continuous hk hℓ).domRestrict
    (fun y => (hs y).injective) (fun y => (hs y).one) (fun y => (hs y).unit_norm) hX ⟨t,ht⟩

theorem prescribed_lengths (hk : 2 ≤ k) (ℓ : Fin (k+1) → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    ∃ (X : Fin (k+1) → ℂ) (Γ : Fin (k+1) → ℝ → ℂ) (d : Cycle Γ),
      Fan X Γ ∧ PhysicalEquation X d ∧
      ∃ r : ℝ, 0 < r ∧ ∀ j, lengths Γ j = r * ℓ j := by
  have ht : (1 : ℝ) ∈ unit := by simp [unit]
  obtain ⟨X,hX⟩ := prescribed_ends hk ℓ hℓ 1 ht
  obtain ⟨Γ,h,hcoef⟩ := sorted_realization hk hX (pathEnd_sorted hk hℓ ht)
  obtain ⟨d,hd⟩ := h.physical
  refine ⟨X,Γ,d,h,hd,lengthScale ℓ 1,lengthScale_pos hk hℓ ht,fun j => ?_⟩
  simpa using realized_lengths h hℓ ht (c := (1:ℂ)) (fun i => by rw [one_mul];exact hcoef i) j

end
end HeunSpectralTrees.LowRadial
