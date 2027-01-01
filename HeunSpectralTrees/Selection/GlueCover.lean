module

public import HeunSpectralTrees.Selection.GlueTransferSeam
public import HeunSpectralTrees.Finite.PairDisjoint

@[expose] public section

/-! # Every point off the rays lies in exactly one of the open sectors -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

open HeunSpectralTrees.Finite

variable {X Y : Fin (k+1) → ℂ} {γ δ : Fin (k+1) → ℝ → ℂ}
    {j l : Fin (k+1)}

theorem fan_cover (h : Fan X γ) (hz : z ∈ rayComplement γ) :
    ∃ i, z ∈ pairSector (pairAt γ i) := by
  obtain ⟨a,b,hh⟩ := h.lifts
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun l ↦ turnValue (γ l) z)
    Finset.univ_nonempty
  have hl := h.adjacent i
  have hr : z ∈ rayComplement (pairAt γ i) := by
    intro j
    cases j <;> exact hz _
  have hg : a i+step k-a i ∈ Ioo (0:ℝ) (2*π) := by rw [add_sub_cancel_left]; exact h.arc
  have hd := natDegree_rootPolynomial X
  have hQ := monic_rootPolynomial X
  have h₀ := (hh i).2.order (hh i).1 (h.ray (i+1)) (h.ray i) h.pos hd hQ h.mult hg
  have ht := turnDifference_cases hl.ray hl.injective h.pos hd hQ h.mult hr
    (i := true) (j := false) (hh i).2 (hh i).1 hg
  change turnValue (γ (i+1)) z-turnValue (γ i) z = _ ∨
    turnValue (γ (i+1)) z-turnValue (γ i) z = _ at ht
  refine ⟨i,hr,?_⟩
  change turnValue (γ (i+1)) z < turnValue (γ i) z
  rcases ht with ht|ht
  · linarith [h₀.1,hi (i+1) (Finset.mem_univ _)]
  · linarith [h₀.2]

theorem sector_off_rays (h : Fan X γ) (hz : z ∈ pairSector (pairAt γ j)) :
    z ∈ rayComplement γ := by
  rintro i ⟨s,rfl⟩
  by_cases hi : i = j
  · subst j
    exact hz.1 false ⟨s,rfl⟩
  apply h.separate hi _ hz
  rcases le_or_gt s 0 with hs|hs
  · rw [(h.ray i).1 s hs]
    exact (h.adjacent i).mark_closure
  exact ((h.adjacent i).edge false s hs).1

theorem fan_cases (h : Fan X γ) (z : ℂ) :
    (∃ i, z ∈ pairSector (pairAt γ i)) ∨ ∃ i s, 0 ≤ s ∧ γ i s = z := by
  by_cases hz : z ∈ rayComplement γ
  · exact Or.inl (fan_cover h hz)
  right
  change ¬ ∀ i, z ∉ range (γ i) at hz
  push Not at hz
  obtain ⟨i,s,rfl⟩ := hz
  rcases le_total s 0 with hs|hs
  · exact ⟨i,0,le_rfl,((h.ray i).1 _ le_rfl).trans ((h.ray i).1 _ hs).symm⟩
  exact ⟨i,s,hs,rfl⟩

end HeunSpectralTrees.Selection
