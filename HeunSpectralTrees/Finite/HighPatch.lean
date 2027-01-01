module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Gluing Lipschitz estimates on a finite closed cover of a convex set -/

namespace HeunSpectralTrees.Finite.High

open Set Filter Topology AffineMap
open scoped NNReal

theorem lipschitz_patch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [MetricSpace F] {ι : Type*} [Finite ι] {s : Set E}
    (hs : Convex ℝ s) (U : ι → Set E) (hu : ∀ i, IsClosed (U i))
    (hcov : s ⊆ ⋃ i, U i) {f : E → F} {K : ℝ≥0}
    (hK : ∀ i, LipschitzOnWith K f (U i)) : LipschitzOnWith K f s := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let g := lineMap x y (k := ℝ)
  have hmap : MapsTo g (Icc (0:ℝ) 1) (⋃ i, U i) :=
    fun _ ht => hcov (hs.mapsTo_lineMap hx hy ht)
  have hc : Continuous g := (lipschitzWith_lineMap x y).continuous
  have hf : ContinuousOn f (⋃ i, U i) :=
    (locallyFinite_of_finite U).continuousOn_iUnion hu (fun i => (hK i).continuousOn)
  let S := {t : ℝ | dist (f x) (f (g t)) ≤ K*(t*dist x y)}
  have hS : IsClosed (S ∩ Icc (0:ℝ) 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le ((continuous_const.dist continuous_id').comp_continuousOn (hf.comp hc.continuousOn hmap))
      (continuous_const.mul (continuous_id'.mul continuous_const)).continuousOn
  have hz : (0:ℝ) ∈ S := by simp [S,g]
  have hs' : Icc (0:ℝ) 1 ⊆ S := by
    apply hS.Icc_subset_of_forall_mem_nhdsWithin hz
    rintro t ⟨ht,htu⟩
    have hh (i : ι) : ∀ᶠ r in 𝓝 t, g r ∈ U i → g t ∈ U i := by
      by_cases h : g t ∈ U i
      · exact Eventually.of_forall fun _ _ => h
      filter_upwards [hc.continuousAt.eventually ((hu i).isOpen_compl.mem_nhds h)]
        with r hr h'
      exact (hr h').elim
    filter_upwards [(eventually_all.mpr hh).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin,(gt_mem_nhds htu.2).filter_mono nhdsWithin_le_nhds] with r hr htr hr'
    have hlt := mem_Ioi.mp htr
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hmap ⟨htu.1.trans hlt.le,(mem_Iio.mp hr').le⟩)
    have he := (hK i).dist_le_mul _ (hr i hi) _ hi
    dsimp [g] at he
    rw [dist_lineMap_lineMap,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hlt.le)] at he
    apply le_trans (dist_triangle _ (f (g t)) _)
    apply le_trans (add_le_add ht he)
    exact le_of_eq (by ring)
  simpa [S,g] using hs' (right_mem_Icc.mpr zero_le_one)

end HeunSpectralTrees.Finite.High
