module

public import HeunSpectralTrees.Finite.PhysicalEdges
public import HeunSpectralTrees.Finite.PhysicalHull

@[expose] public section

/-! # Ordered logarithms of the tips on physical axes -/

namespace HeunSpectralTrees.Finite.Cycle

open LowRadial Set
open scoped Real

noncomputable section

variable {k : ℕ} {X Q : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ} (d : Cycle Γ)

theorem distinct (h : Fan X Γ) : Function.Injective d.tips := by
  intro i j he
  have hs : (1:ℝ) ∈ Ioc (0:ℝ) 1 := right_mem_Ioc.mpr zero_lt_one
  exact Classical.byContradiction fun hn => d.disjoint_axes h hn hs hs he

theorem nonzero (h : Fan X Γ) (i : Fin (k+1)) : d.tips i ≠ 0 :=
  d.positive_ne h i (right_mem_Ioc.mpr zero_lt_one)

theorem sorted (h : Fan X Γ) (σ : Equiv.Perm (Fin (k+1)))
    (he : ∀ j, Complex.exp (Q j) = d.tips (σ j)) (hg : ∀ j, 0 ≤ gap Q j) :
    Good Q ∧ ∀ j, gap Q j < π := by
  have hu := tip_gap (d.hull h).2 σ he hg
  refine ⟨⟨fun i => ⟨hg i,(hu i).le⟩,?_⟩,hu⟩
  intro i j hh
  exact σ.injective (d.distinct h (((he i).symm.trans hh).trans (he j)))

end
end HeunSpectralTrees.Finite.Cycle
