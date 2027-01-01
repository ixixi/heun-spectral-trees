module

public import HeunSpectralTrees.Selection.GlueModelLift

@[expose] public section

/-! # Matching the two half-strips on the slant and roof -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

theorem Developed.physical_closed (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hw : w ∈ closure (modelHalf k (seamWidth Γ) i)) :
    physical k Γ P i w ∈ closure (pairSector Γ) ∧
    P (physical k Γ P i w) = modelMap k (seamWidth Γ) i w := by
  by_cases hz : w.im = 0
  · have he : (w.re:ℂ) = w := Complex.ext rfl hz.symm
    have hr := (model_base h.order h.width.1.1 i w.re).mp (by rwa [he])
    rw [← he,physical_real,hp.boundary h hd i hr]
    refine ⟨?_,rfl⟩
    rcases hr.eq_or_lt with hh|hh
    · rw [(h.ray i).1 _ hh.ge]
      exact h.mark_closure
    exact (h.edge i _ hh).1
  obtain ⟨hx,hy⟩ := hp.physical_in h hd (i := i) (w := w) ⟨hw,hz⟩
  exact ⟨subset_closure hx,hy⟩

theorem Developed.physical_injective (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G) (i : Bool) :
    InjOn (physical k Γ P i) (closure (modelHalf k (seamWidth Γ) i)) := by
  intro x hx y hy he
  apply Finite.Model.injective h.order h.width.1.1 i hx hy
  rw [← (hp.physical_closed h hd hx).2,← (hp.physical_closed h hd hy).2,he]

theorem Developed.physical_separate (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hw : w ∈ modelHalf k (seamWidth Γ) i)
    (hz : z ∈ closure (modelHalf k (seamWidth Γ) (!i))) :
    physical k Γ P (!i) z ≠ physical k Γ P i w := by
  intro he
  apply Finite.Model.separate h.order h.width.1.1 i hw hz
  rw [← (hp.physical_closed h hd (subset_closure hw)).2,← (hp.physical_closed h hd hz).2,he]

theorem Developed.physical_match (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hw : w ∈ modelSide k (seamWidth Γ) false)
    (hz : z ∈ modelSide k (seamWidth Γ) true)
    (he : modelMap k (seamWidth Γ) false w = modelMap k (seamWidth Γ) true z) :
    physical k Γ P false w = physical k Γ P true z := by
  obtain ⟨hu,hv⟩ := hp.physical_in h hd hz
  exact hp.physical_eq h hd hw hu (hv.trans he.symm)

theorem Developed.physical_axis (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hs : s ∈ Icc (0:ℝ) 1) :
    physical k Γ P false ((s:ℂ)*bothTips k (seamWidth Γ) false) =
      physical k Γ P true ((s:ℂ)*bothTips k (seamWidth Γ) true) := by
  rcases hs.1.eq_or_lt with he|he
  · subst s
    simp [physical,(h.ray true).1 _ le_rfl,(h.ray false).1 _ le_rfl]
  exact hp.physical_match h hd (model_edge h.order h.width.1.1 false s ⟨he,hs.2⟩)
    (model_edge h.order h.width.1.1 true s ⟨he,hs.2⟩) (along_edge h.order h.width.1.1 hs)

theorem Developed.physical_roof (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hs : 0 ≤ s) :
    physical k Γ P false (bothTips k (seamWidth Γ) false+s) =
      physical k Γ P true (bothTips k (seamWidth Γ) true+s) :=
  hp.physical_match h hd (model_roof h.order h.width.1.1 false s hs)
    (model_roof h.order h.width.1.1 true s hs) (along_roof h.order h.width.1.1 hs)

end HeunSpectralTrees.Selection
