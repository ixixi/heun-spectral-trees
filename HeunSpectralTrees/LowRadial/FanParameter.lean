module

public import HeunSpectralTrees.Selection.GlueFanUnique
public import HeunSpectralTrees.LowRadial.SortedFan

@[expose] public section

/-! # A continuous family of ordered seams from rigidity with fixed ends -/

namespace HeunSpectralTrees.LowRadial
open Set Filter Topology Geometry Selection HeunSpectralTrees.Finite
open WidthClosure LowContact.Motion
noncomputable section

variable {k : ℕ} {D : Type*} [TopologicalSpace D] [FirstCountableTopology D]
    {A X : D → Fin (k+1) → ℂ} {Γ : D → Fin (k+1) → ℝ → ℂ}

omit [TopologicalSpace D] [FirstCountableTopology D] in
theorem sorted_realization (hk : 2 ≤ k) {y : D} {Y : Fin (k+1) → ℂ}
    (h : Realizes A y Y) (hs : SortedEnds (A y)) :
    ∃ Δ : Fin (k+1) → ℝ → ℂ, Fan Y Δ ∧ ∀ i, terminalCoefficient (Δ i) = A y i := by
  have hh (i) : ∃ γ, RayAt (Y,(0:ℂ)) γ ∧ terminalCoefficient γ = A y i := h.2 i
  choose γ hr ht using hh
  exact ⟨γ,fan_from_ends hk h.1 hr ht hs,ht⟩

omit [TopologicalSpace D] [FirstCountableTopology D] in
theorem sorted_unique (hk : 2 ≤ k) {y : D} {Y Z : Fin (k+1) → ℂ}
    (hs : SortedEnds (A y)) (hy : Realizes A y Y) (hz : Realizes A y Z) :
    rootPolynomial Y = rootPolynomial Z := by
  obtain ⟨δ,hδ,hδ'⟩ := sorted_realization hk hy hs
  obtain ⟨η,hη,hη'⟩ := sorted_realization hk hz hs
  exact matched_fans_unique hδ hη (fun i => (hδ' i).trans (hη' i).symm)

theorem continuous_of_rigidity (hk : 2 ≤ k) (ha : Continuous A)
    (hs : ∀ y, SortedEnds (A y)) (hx : ∀ y, Realizes A y (X y))
    (hf : ∀ y, Fan (X y) (Γ y)) (he : ∀ y i, terminalCoefficient (Γ y i) = A y i) (i : Fin (k+1)) :
    Continuous (fun p : D × ℝ => Γ p.1 i p.2) := by
  refine continuous_seams hk ha (fun y => (hs y).injective) hx ?_
    (fun y i => (hf y).ray i) he i
  intro y Y hY
  obtain ⟨δ,hδ,hδ'⟩ := sorted_realization hk hY (hs y)
  exact matched_fans_unique hδ (hf y) (fun j => (hδ' j).trans (he y j).symm)

theorem moving_of_rigidity {A X : ℝ → Fin (k+1) → ℂ} {Γ : ℝ → Fin (k+1) → ℝ → ℂ}
    {d : ∀ t, Cycle (Γ t)} {ℓ : Fin (k+1) → ℝ}
    (hk : 2 ≤ k) (hℓ : ∀ i, 0 < ℓ i)
    (ha : ContinuousOn A unit) (hs : ∀ t ∈ unit, SortedEnds (A t))
    (hx : ∀ t ∈ unit, Realizes A t (X t))
    (hf : ∀ t ∈ unit, Fan (X t) (Γ t))
    (he : ∀ t ∈ unit, ∀ i, terminalCoefficient (Γ t i) = A t i)
    (hd : ∀ t ∈ unit, PhysicalEquation (X t) (d t))
    (hl : ∀ t ∈ unit, ∃ r : ℝ, ∀ i, lengths (Γ t) i = r * ((1-t)+t*ℓ i)) :
    MovingAxes ℓ (fun t j => (d t).tips j / (d t).tips 0)
      (fun t j s => (d t).axis j s / (d t).tips 0) := by
  obtain ⟨B,hB⟩ := normalized_bound hk
  refine moving_of_fan_of_bound hℓ (fun t h => hB _ (hx t h).1) ?_ hf hd hl
  intro j
  have hc := continuous_of_rigidity (X := fun t : unit => X t) (Γ := fun t : unit => Γ t)
    hk ha.domRestrict (fun t => hs _ t.property) (fun t => hx _ t.property)
    (fun t => hf _ t.property) (fun t => he _ t.property) j
  let f : (unit ×ˢ Ici (0:ℝ)) → unit × ℝ := fun p => (⟨p.val.1,p.property.1⟩,p.val.2)
  have hg : Continuous f := by unfold f;fun_prop
  exact continuousOn_iff_continuous_domRestrict.mpr (hc.comp hg)

end
end HeunSpectralTrees.LowRadial
