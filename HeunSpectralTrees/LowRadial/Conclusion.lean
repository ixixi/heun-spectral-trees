module

public import HeunSpectralTrees.LowRadial.Move
public import HeunSpectralTrees.LowRadial.Sort
public import HeunSpectralTrees.LowRadial.Initial

@[expose] public section

/-! # Angular signs from the radial integral formulas -/

namespace HeunSpectralTrees.LowRadial
open HeunSpectralTrees.Finite HeunSpectralTrees.Finite.Low
noncomputable section

variable {k : ℕ} {R : (Fin (k+1) → ℂ) → Fin (k+1) → ℂ}

/-- The two contour sums, positivity of all intervals, and one-sided phase rule. -/
def CrossingFormula (R : (Fin (k+1) → ℂ) → Fin (k+1) → ℂ) :=
  ∀ P, Good P → ∀ s b (o : Order), ‖b‖ = 1 → Rays P s o.m b →
    o.Legal k → InOrder P s o →
    ∃ (p q : ℕ → ℝ) (a : ℂ), (∀ i ≤ o.m, 0 < p i) ∧
      (∀ i ≤ k+1-o.m, 0 < q i) ∧ RayIdentity k o.m p q ∧ a ≠ 0 ∧
      ∀ j : Fin (k+1), R P (s+j) = a * actualPeriods k o p q j.val

theorem vertex_periods (hk : k = 3 ∨ k = 4) (hc : CrossingFormula R)
    (P) (hp : Good P) (hv : Vertex P) :
    ∃ (s : Fin (k+1)) (o : Order) (w : ℕ → ℝ) (a : ℂ),
      o.Legal k ∧ (∀ j < k, 0 < w j) ∧ a ≠ 0 ∧
      ∀ j : Fin (k+1), R P (s+j) = a*rayPeriods k o w j.val := by
  obtain ⟨s,m,b,hm,hm',hb,hr⟩ := vertex_rays hv
  obtain ⟨o,rfl,ho,horder⟩ := rays_order hp hm hm' hr
  obtain ⟨p,q,a,hu,hw,h,ha,hp'⟩ := hc P hp s b o hb hr ho horder
  refine ⟨s,o,middle k o.m p q,a,ho,join_pos hm' hu hw,ha,?_⟩
  rw [periods_actual hk ho h]
  exact hp'

theorem angular_actual (hk : k = 3 ∨ k = 4)
    (hc : ContinuousPeriods R) (hd : SmoothPeriods R)
    (ha : ∀ P, Good P → ClosedArea (R P)) (hf : CrossingFormula R)
    (Q) (hQ : Good Q) : Clockwise (R Q) := by
  refine angular_closed hk hc hd ha ?_ Q hQ
  intro P hp hv
  obtain ⟨s,o,w,a,ho,hw,ha',h⟩ := vertex_periods hk hf P hp hv
  exact ⟨s,o,.radial,w,a,ho,True.intro,hw,ha',h⟩

theorem angular_exchanged (hk : k = 4)
    (hc : ContinuousPeriods R) (hd : SmoothPeriods R)
    (ha : ∀ P, Good P → ClosedArea (R P)) (hf : CrossingFormula R)
    (Q) (hQ : Good Q) (f : Bool) (i : Fin (k+1)) :
    Clockwise (moveAt f i (R Q)) := by
  refine angular_closed (.inr hk) (hc.move f i) (hd.move f i)
    (fun P hp => (ha P hp).move (by omega) f i) ?_ Q hQ
  intro P hp hv
  obtain ⟨s,o,w,a,ho,hw,ha',h⟩ := vertex_periods (.inr hk) hf P hp hv
  obtain ⟨l,rfl⟩ := (Equiv.addLeft s).surjective i
  exact ⟨s,o,indexMove f l,w,a,ho,indexMove_legal hk f l,hw,ha',move_formula (by omega) h f l⟩

end
end HeunSpectralTrees.LowRadial
