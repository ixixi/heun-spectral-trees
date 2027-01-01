module

public import HeunSpectralTrees.Finite.PhysicalCycle
public import HeunSpectralTrees.Finite.PhysicalPlane
public import HeunSpectralTrees.Finite.PairDisjoint
public import HeunSpectralTrees.LowRadial.SectorTraces

@[expose] public section

/-! # The separated-sector hypotheses for the tip-hull argument -/

namespace HeunSpectralTrees.Finite.Cycle

open High.Strip LowContact.Hull LowRadial Selection Set
open scoped ComplexConjugate

noncomputable section

variable {k : ℕ} {Γ : Fin (k+1) → ℝ → ℂ} {X : Fin (k+1) → ℂ}

theorem sector_chain (d : Cycle Γ) (h : Fan X Γ) :
    SectorChain k (radii Γ) (lengths Γ) (fun i => (d i).A) (fun i => (d i).B) d.axis := by
  refine ⟨h.order,h.lengths_pos,fun _ => sector_height h.order _,
    fun i => (d i).first.plane (open_H _ _),
    fun i => (d i).second.plane (Complex.conjCLE.toHomeomorph.isOpenMap _ (open_H _ _)),
    ⟨Equiv.subRight 1,fun i s hs => (d.junction i s hs).symm⟩,
    fun i => (d i).roof,fun _ _ _ => rfl,fun i t ht => ((d i).axis t ht).symm⟩

theorem separated (d : Cycle Γ) (h : Fan X Γ) :
    SeparatedSectors k (radii Γ) (lengths Γ) (fun i => (d i).A) (fun i => (d i).B) d.axis := by
  have ha (i) := (d i).first.maps.closure_of_continuousOn (d i).first.closed
  have hb (i) := (d i).second.maps.closure_of_continuousOn (d i).second.closed
  refine ⟨d.sector_chain h,fun i => (d i).first.edge,fun i => (d i).second.edge,?_,?_,?_,?_⟩
  · intro j a haj i hij w hw he
    exact h.separate hij (ha i hw) (he.symm ▸ (d j).first.maps haj)
  · intro j a haj i hij w hw he
    exact h.separate hij (hb i hw) (he.symm ▸ (d j).second.maps haj)
  · intro j a haj i w hw
    by_cases hij : i = j
    · subst i
      exact (d j).separate₁ a haj w hw
    intro he
    exact h.separate hij (hb i hw) (he.symm ▸ (d j).first.maps haj)
  intro j a haj i w hw
  by_cases hij : i = j
  · subst i
    exact (d j).separate₂ a haj w hw
  intro he
  exact h.separate hij (ha i hw) (he.symm ▸ (d j).second.maps haj)

end
end HeunSpectralTrees.Finite.Cycle
