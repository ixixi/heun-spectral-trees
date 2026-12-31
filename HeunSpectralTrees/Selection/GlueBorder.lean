module

public import HeunSpectralTrees.Selection.GlueSides
public import HeunSpectralTrees.Selection.GlueEndEscape
public import Mathlib.Topology.ExtendFrom

/-!
# Interior, regular edges, and the apex of the closed sector
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {Q : ℂ[X]} {z a t : ℂ}
    {Γ : Bool → ℝ → ℂ} {F g B G : ℂ → ℂ} {U : Set ℂ}

theorem AdjacentPair.border (h : AdjacentPair ξ t Γ) (hz : z ∈ closure (pairSector Γ)) :
    z ∈ pairSector Γ ∨ z = t ∨ ∃ i s, 0 < s ∧ Γ i s = z := by
  by_cases he : z ∈ rayComplement Γ
  · obtain ⟨l,hl,_⟩ := h.tip
    rw [← h.component hl] at hz ⊢
    exact Or.inl (component_closed_in_open (open_rayComplement h.ray h.pos
      (natDegree_rootPolynomial ξ) (monic_rootPolynomial ξ) h.mult) he hz)
  change ¬ ∀ i, z ∉ range (Γ i) at he
  push Not at he
  obtain ⟨i,s,rfl⟩ := he
  rcases le_or_gt s 0 with hs|hs
  · exact Or.inr (Or.inl ((h.ray i).1 _ hs))
  exact Or.inr (Or.inr ⟨i,s,hs,rfl⟩)

theorem flatImage.pull (h : flatImage k Q t g F z) (hk : 0 < k) :
    (deriv F z / deriv g z)^k = (g z-t) / Q.eval (g z) := by
  rw [div_pow,div_eq_div_iff (pow_ne_zero _ (h.nonzero hk)) h.2.2.2.1,mul_comm]
  exact h.2.2.2.2.2.symm

theorem SectorDevelopment.radius_pull (h : SectorDevelopment k Q t a U B G)
    (hk : 0 < k) (hz : g z ∈ U) (hg : flatImage k Q t g F z) :
    tipRadius k a G (g z) = ‖tipField a B G (g z) * deriv F z / deriv g z‖ := by
  rw [h.radius_eq hk hz hg.2.2.1 hg.2.2.2.1 (hg.pull hk),mul_div_assoc]

end HeunSpectralTrees.Selection
