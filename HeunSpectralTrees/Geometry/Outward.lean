module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # A radial derivative with an increasing sign factor -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Set

variable {r L x y : ℝ} {f g : ℝ → ℝ}

/-- If the sign of the derivative is controlled by a factor increasing
above a threshold, that factor must be positive at every point above it. -/
theorem above_threshold_positive (hf : Continuous f) (h₀ : f 0 ≤ r)
    (hd : ∀ t ∈ Ioc 0 L, r < f t → DifferentiableAt ℝ f t ∧
      (g t ≤ 0 → deriv f t ≤ 0) ∧ 0 < deriv g t)
    (hx : x ∈ Icc 0 L) (hr : r < f x) :
    0 < g x := by
  have hc : IsCompact (Icc 0 x ∩ f ⁻¹' Iic r) :=
    isCompact_Icc.inter_right (isClosed_Iic.preimage hf)
  obtain ⟨a,⟨ha,ha'⟩,hge⟩ := hc.exists_isGreatest
    ⟨0,⟨le_rfl,hx.1⟩,h₀⟩
  change f a ≤ r at ha'
  have hh (t : ℝ) (ht : t ∈ Ioc a x) :
      DifferentiableAt ℝ f t ∧ (g t ≤ 0 → deriv f t ≤ 0) ∧ 0 < deriv g t := by
    have h₁ := ha.1.trans_lt ht.1
    exact hd t ⟨h₁,ht.2.trans hx.2⟩
      (lt_of_not_ge fun h => ht.1.not_ge (hge ⟨⟨h₁.le,ht.2⟩,h⟩))
  have hg : StrictMonoOn g (Ioc a x) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc a x) ?_ ?_
    · exact fun t ht => (differentiableAt_of_deriv_ne_zero
        (hh t ht).2.2.ne').continuousAt.continuousWithinAt
    · exact fun t ht => (hh t (interior_subset ht)).2.2
  by_contra! he
  have ha₀ : a < x := lt_of_le_of_ne ha.2 (fun h => hr.not_ge (h ▸ ha'))
  have hm : AntitoneOn f (Icc a x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a x) hf.continuousOn ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hh t (Ioo_subset_Ioc_self ht)).1.differentiableWithinAt
    · rw [interior_Icc]
      exact fun t ht => (hh t (Ioo_subset_Ioc_self ht)).2.1
        ((hg (Ioo_subset_Ioc_self ht) ⟨ha₀,le_rfl⟩ ht.2).le.trans he)
  exact hr.not_ge ((hm (left_mem_Icc.mpr ha.2) (right_mem_Icc.mpr ha.2) ha.2).trans ha')

theorem above_threshold_increasing (hf : Continuous f)
    (hd : ∀ t ∈ Ioc 0 L, r < f t → 0 < deriv f t)
    (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) (hxy : x < y) (hr : r < f x) :
    f x < f y := by
  have hmono (t : ℝ) (ht : t ∈ Ioc x y) (hp : ∀ u ∈ Ioo x t, r < f u) : f x < f t := by
    have hm : StrictMonoOn f (Icc x t) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc x t) hf.continuousOn ?_
      rw [interior_Icc]
      intro u hu
      exact hd u ⟨hx.1.trans_lt hu.1,hu.2.le.trans (ht.2.trans hy.2)⟩ (hp u hu)
    exact hm (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1
  have hc : IsCompact (Icc x y ∩ f ⁻¹' Iic r) :=
    isCompact_Icc.inter_right (isClosed_Iic.preimage hf)
  by_cases he : (Icc x y ∩ f ⁻¹' Iic r).Nonempty
  · obtain ⟨a,⟨ha,ha'⟩,hle⟩ := hc.exists_isLeast he
    change f a ≤ r at ha'
    have ht : x < a := lt_of_le_of_ne ha.1 (fun h => (h ▸ hr).not_ge ha')
    exact False.elim ((hr.trans (hmono a ⟨ht,ha.2⟩ (fun u hu => lt_of_not_ge fun h =>
      hu.2.not_ge (hle ⟨⟨hu.1.le,hu.2.le.trans ha.2⟩,h⟩)))).not_ge ha')
  · exact hmono y ⟨hxy,le_rfl⟩ (fun u hu => lt_of_not_ge fun h =>
      he ⟨u,Ioo_subset_Icc_self hu,h⟩)

end HeunSpectralTrees.Geometry
