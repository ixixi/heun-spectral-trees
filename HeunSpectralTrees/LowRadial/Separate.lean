module

public import HeunSpectralTrees.LowRadial.Radial
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

/-! # At most one moving singularity can approach a given point -/

namespace HeunSpectralTrees.LowRadial
open Set Filter Topology
noncomputable section

variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem product_continuousAt (s : Finset ι) {g : X → ι → ℂ} {x : X}
    (h : ∀ j ∈ s, ContinuousAt (fun z => g z j) x) :
    ContinuousAt (fun z => ∏ j ∈ s, g z j) x := by
  induction s using Finset.induction_on with
  | empty => simp; exact continuousAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem single_exception {K : Set Y} (hK : IsCompact K) (f : X → Y → ι → ℂ)
    {x : X} (h : ∀ y ∈ K, ∃ i, ∀ j, j ≠ i →
      ContinuousAt (fun p : X × Y => f p.1 p.2 j) (x,y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 x, ∀ y ∈ K,
      ∃ i, ‖∏ j ∈ Finset.univ.erase i, f z y j‖ ≤ C := by
  let P (S : Set Y) := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 x, ∀ y ∈ S,
      ∃ i, ‖∏ j ∈ Finset.univ.erase i, f z y j‖ ≤ C
  refine hK.induction_on (p := P) ⟨0,le_rfl,by simp⟩ ?_ ?_ ?_
  · rintro S T hst ⟨C,hC,hT⟩
    exact ⟨C,hC,hT.mono fun z hz y hy => hz y (hst hy)⟩
  · rintro S T ⟨C,hC,hS⟩ ⟨D,_,hT⟩
    refine ⟨max C D,le_max_of_le_left hC,?_⟩
    filter_upwards [hS,hT] with z hz hz'
    intro y hy
    rcases hy with h|h
    · obtain ⟨i,hi⟩ := hz y h
      exact ⟨i,hi.trans (le_max_left _ _)⟩
    · obtain ⟨i,hi⟩ := hz' y h
      exact ⟨i,hi.trans (le_max_right _ _)⟩
  · intro y hy
    obtain ⟨i,hi⟩ := h y hy
    let g := fun p : X × Y => ∏ j ∈ Finset.univ.erase i, f p.1 p.2 j
    have hg : ContinuousAt g (x,y) :=
      product_continuousAt _ (g := fun p : X × Y => f p.1 p.2) fun j hj => hi j (Finset.mem_erase.mp hj).1
    have he : ∀ᶠ p in 𝓝 (x,y), ‖g p‖ < ‖g (x,y)‖ + 1 :=
      hg.norm.eventually (gt_mem_nhds (by linarith))
    rw [nhds_prod_eq] at he
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp he
    refine ⟨V,mem_nhdsWithin_of_mem_nhds hV,‖g (x,y)‖ + 1,by positivity,?_⟩
    exact eventually_of_mem hU fun z hz y' hy' =>
      ⟨i,(show ‖g (z,y')‖ < _ from hUV (show (z,y') ∈ U ×ˢ V from ⟨hz,hy'⟩)).le⟩

end
end HeunSpectralTrees.LowRadial
