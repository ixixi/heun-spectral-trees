module

public import HeunSpectralTrees.Finite.LowRecurrence
public import HeunSpectralTrees.LowRadial.MovingContacts
public import HeunSpectralTrees.LowContact.MatchInitial

@[expose] public section

/-! # From the normalized physical axes to the contact induction -/

namespace HeunSpectralTrees.Finite.Low

open Set LowRadial LowContact.Motion LowContact.Motion.Broken
open scoped Real ComplexConjugate RealInnerProductSpace

noncomputable section

variable {k : ℕ} {ℓ : Fin (k+1) → ℝ} {X : ℝ → Fin (k+1) → ℂ}
    {g : ℝ → Fin (k+1) → ℝ → ℂ} {A : ℝ → Fin (k+1) → Arm}

theorem normalized_hull (h : MovingAxes ℓ X g) (t : ℝ) (ht : t ∈ unit) :
    (0:ℂ) ∈ interior (convexHull ℝ (range (X t))) := by
  obtain ⟨_,_,d,hf,_,_,he,_⟩ := h.physical t ht
  rw [he]
  apply tips_interior
  intro n hn
  have hm : n / conj (d.tips 0) ≠ 0 :=
    div_ne_zero hn (by simpa using d.nonzero hf 0)
  obtain ⟨j,hj⟩ := positive_of_interior (d.hull hf).2 _ hm
  refine ⟨j,?_⟩
  rw [Complex.inner,map_div₀,Complex.conj_conj,← mul_div_assoc] at hj
  rw [Complex.inner,div_mul_eq_mul_div]
  exact hj

def LiftAxes (ℓ : Fin (k+1) → ℝ) (X : ℝ → Fin (k+1) → ℂ)
    (g : ℝ → Fin (k+1) → ℝ → ℂ) (A : ℝ → Fin (k+1) → Arm) : Prop :=
  LiftedStar X A (fun t j => deriv (g t j))
    (fun t j s => MovingAxes.speedWeight ℓ t j / deriv (g t j) s)

theorem axes_weight (h : MovingAxes ℓ X g) (ha : LiftAxes ℓ X g A)
    {t : ℝ} (ht : t ∈ unit) (j : Fin (k+1)) (s : ℝ) (hs : s ∈ core) :
    (A t j).weight s = MovingAxes.speedWeight ℓ t j :=
  (LiftedStar.weight ha t ht j s hs).trans (h.product _ ht _ _ hs)

theorem speed_phase (ℓ : Fin (k+1) → ℝ) (t : ℝ) (j : Fin (k+1)) :
    MovingAxes.speedWeight ℓ t j * phaseWeight j =
    commonRotation k (lengthScale ℓ t) * ↑((1-t)+t*ℓ j) := by
  unfold MovingAxes.speedWeight flatWeight phaseWeight
  rw [mul_right_comm _ _ (phase k _),mul_assoc _ (phase k _) (phase k _),← phase_add,
    show 2*(j.val:ℤ) + -2*j.val = 0 by ring,phase_zero,mul_one]

theorem physical_path (hk : k = 3 ∨ k = 4) (h : MovingAxes ℓ X g)
    (he : ∀ t ∈ unit, ∀ j, (A t j).curve = g t j) (hl : LiftAxes ℓ X g A)
    (hx : ∀ j, X 0 j = Complex.exp (regular k j))
    {r : ℝ → ℝ} (hc : ContinuousOn r unit) (hp : ∀ s ∈ core, 0 < r s)
    (hs : ∀ j, ∀ s ∈ core, g 0 j s = X 0 j * (r s:ℂ)) :
    ∃ Q C, PathData X Q A C := by
  obtain ⟨Q,hq,hq₀,hlg⟩ := log_path h.tips h.nonzero (fun i => (hx i).symm)
  obtain ⟨C,hn,hm⟩ := matches_initial h he hl hx hc hp hs
  refine ⟨Q,C,hk,h.tips,hq,hq₀,hlg,normalized_hull h,h.injective,
    star_transport h.order h.tips h.injective h.nonzero hl,hn,by rwa [hq₀],?_,
    (physical_contacts h hx hc hp hs).2⟩
  intro t ht
  refine ⟨_,h.factor_ne t ht,fun j => ⟨_,interpolation_pos h.length ht j,?_⟩⟩
  rw [(A t j).constant_moment (axes_weight h hl ht j),speed_phase]

end
end HeunSpectralTrees.Finite.Low
