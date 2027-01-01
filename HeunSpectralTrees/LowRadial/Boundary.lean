module

public import HeunSpectralTrees.LowRadial.Angular

@[expose] public section

/-! # The finite signed-area and two-ray inputs to the angular inequality -/

namespace HeunSpectralTrees.LowRadial
open Complex Real Set Filter Topology
open HeunSpectralTrees.Finite HeunSpectralTrees.Finite.Low
open scoped ComplexConjugate
noncomputable section

variable {k : ℕ} {R : (Fin (k+1) → ℂ) → Fin (k+1) → ℂ}

def AreaLists (R : (Fin (k+1) → ℂ) → Fin (k+1) → ℂ) :=
  ∀ P, Good P → ∀ i, ∃ xs : List ℂ,
    (R P i :: R P (i+1) :: xs).length = k+1 ∧
    (R P i :: R P (i+1) :: xs).sum = 0 ∧
    0 < area k (R P i :: R P (i+1) :: xs)

/-- The common nonzero scale and cyclic start are both allowed to depend on the vertex. -/
def TwoRays (V : Fin (k+1) → ℂ) :=
  ∃ (s : Fin (k+1)) (o : Order) (op : Move) (w : ℕ → ℝ) (a : ℂ),
    o.Legal k ∧ op.Legal k ∧ (∀ j < k, 0 < w j) ∧ a ≠ 0 ∧
    ∀ j : Fin (k+1), V (s+j) = a*exchange k (rayPeriods k o w) op j.val

theorem half_of_area (hk : k = 3 ∨ k = 4) (ha : AreaLists R) : RightHalf R := by
  intro Q hQ i
  obtain ⟨xs,hl,hs,h⟩ := ha Q hQ i
  exact adjacent_halfplane hk _ _ xs hl hs h

theorem signs_of_rays (hk : k = 3 ∨ k = 4) {V : Fin (k+1) → ℂ} (h : TwoRays V) :
    Clockwise V := by
  obtain ⟨s,o,op,w,a,ho,hop,hw,ha,hV⟩ := h
  have hb := boundary_orientation hk ho hop hw ha
  intro i
  obtain ⟨j,rfl⟩ := (Equiv.addLeft s).surjective i
  change (conj (V (s+j))*V (s+j+1)).im < 0
  rw [add_assoc,hV,hV]
  exact hb j

theorem angular_finite (hk : k = 3 ∨ k = 4) (hc : ContinuousPeriods R)
    (hd : SmoothPeriods R) (ha : AreaLists R)
    (hv : ∀ P, Good P → Vertex P → TwoRays (R P))
    (Q) (hQ : Good Q) : Clockwise (R Q) :=
  angular hk hc hd (half_of_area hk ha) (fun P hp he => signs_of_rays hk (hv P hp he)) Q hQ

end
end HeunSpectralTrees.LowRadial
