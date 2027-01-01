module

public import HeunSpectralTrees.LowRadial.SectorTraces
public import HeunSpectralTrees.LowRadial.ApexTips

@[expose] public section

/-! # The axes and the convex hull of the tips -/

namespace HeunSpectralTrees.LowRadial
open Set Filter Topology HeunSpectralTrees.Geometry
open scoped Real
noncomputable section

variable {k : ℕ} {A B : Fin (k+1) → ℂ → ℂ} {ℓ r : Fin (k+1) → ℝ}
    {γ : Fin (k+1) → ℝ → ℂ} {a : ℂ} {X Q : Fin (k+1) → ℂ}

theorem tip_hull (h : SeparatedSectors k r ℓ A B γ)
    (ho : ∀ j, γ j 0 = 0) (hx : ∀ j, γ j 1 = X j)
    (ha : ‖a‖ = 1) (hd : ∀ j, Tendsto (fun s => unitDirection (γ j s)) (𝓝[>] 0)
      (𝓝 (a*phase (2*π*j.val/(k+1))))) :
    axisUnion γ ⊆ convexHull ℝ (range X) ∧
    (0:ℂ) ∈ interior (convexHull ℝ (range X)) := by
  have hp := apex_positive h.order ha hd
  have hs := axes_subset h.traces ho hx hp
  exact ⟨hs,tips_interior (positive_tips_of_axes hs hp)⟩

theorem tip_gap (hi : (0:ℂ) ∈ interior (convexHull ℝ (range X)))
    (σ : Equiv.Perm (Fin (k+1))) (hx : ∀ j, Complex.exp (Q j) = X (σ j))
    (hb : ∀ r, 0 ≤ gap Q r) (m : Fin (k+1)) : gap Q m < π :=
  positive_gap (positive_of_interior hi) σ hx hb m

end
end HeunSpectralTrees.LowRadial
