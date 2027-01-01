module

public import HeunSpectralTrees.Finite.HighPhysicalEnds
public import HeunSpectralTrees.Main.MarkPolygon

@[expose] public section

/-! # Full-tie orientation from physical sector charts and the numerical estimate -/

namespace HeunSpectralTrees.Finite.High

open Selection Geometry Transfer
open scoped Real

noncomputable section

variable {k : ℕ}

def FullDevelopment (k : ℕ) : Prop :=
  ∀ X : Fin (k+1) → ℂ, divisorProduct X ≠ 0 →
    Nat.card {γ // RayAt (X,(0:ℂ)) γ} = k+1 →
    ∀ Γ : Fin (k+1) → ℝ → ℂ, (∀ i, RayAt (X,(0:ℂ)) (Γ i)) →
    StartsInOrder Γ 0 →
    ∃ r : Radii k, ∃ d : Developing r Γ 0, r.sectors.cylinder = 1 ∧ d.LocalModels

theorem full_of_box (hk : 5 ≤ k) {q : Fin 6} (hq : (constants q).HasOrder k)
    (hv : Verified q (constants q).initial) (h : FullDevelopment k) :
    FullOrientation k := by
  intro X hx hn Γ hΓ hs
  obtain ⟨r,d,hc,hm⟩ := h X hx hn Γ hΓ hs
  have hr := regular_simple (by omega : 2 ≤ k) hx
  exact d.orientation hq hv hΓ (natDegree_rootPolynomial X) (monic_rootPolynomial X)
    hr.1 hr.2 hs hc (d.relative_bot hm) (d.relative_top hm hc)

end
end HeunSpectralTrees.Finite.High
