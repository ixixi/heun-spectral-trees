module

public import HeunSpectralTrees.Geometry.Metric
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # The cost of crossing an annulus -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Set MeasureTheory Polynomial
open scoped Interval

/-- Stop at the first visit to the outer region and start the crossing
at the last previous visit to the inner region. No monotonicity is required. -/
theorem crossing_interval {f : ℝ → ℝ} {L r R : ℝ} (hL : 0 ≤ L)
    (hf : ContinuousOn f (Icc 0 L)) (h₀ : f 0 ≤ r) (h₁ : R ≤ f L) :
    ∃ a b, 0 ≤ a ∧ a ≤ b ∧ b ≤ L ∧ f a ≤ r ∧ R ≤ f b ∧
      ∀ x ∈ Ioo a b, r < f x ∧ f x < R := by
  have hc : IsCompact (Icc 0 L ∩ f ⁻¹' Ici R) :=
    isCompact_Icc.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨b,⟨hb,hb'⟩,hle⟩ := hc.exists_isLeast ⟨L, ⟨hL,le_rfl⟩, h₁⟩
  have hfb := hf.mono (Icc_subset_Icc le_rfl hb.2)
  have hd : IsCompact (Icc 0 b ∩ f ⁻¹' Iic r) :=
    isCompact_Icc.of_isClosed_subset
      (hfb.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨a,⟨ha,ha'⟩,hge⟩ := hd.exists_isGreatest ⟨0, ⟨le_rfl,hb.1⟩, h₀⟩
  refine ⟨a,b,ha.1,ha.2,hb.2,ha',hb',fun x hx => ?_⟩
  have h₀x := ha.1.trans hx.1.le
  exact ⟨lt_of_not_ge fun h => hx.1.not_ge (hge ⟨⟨h₀x, hx.2.le⟩,h⟩),
    lt_of_not_ge fun h => hx.2.not_ge (hle ⟨⟨h₀x,hx.2.le.trans hb.2⟩,h⟩)⟩

/-- A lower bound for the density on an open annulus yields a lower bound
for every admissible cost from its center to the exterior. -/
theorem crossing_cost {k : ℕ} {Q : Polynomial ℂ} {t z w : ℂ}
    {r R c u : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (hw : R ≤ ‖w-z‖)
    (hd : ∀ y : ℂ, r < ‖y-z‖ → ‖y-z‖ < R → c ≤ density k Q t y)
    (hu : u ∈ pathCosts k Q t z {w}) : c * (R-r) ≤ u := by
  obtain ⟨L,v,hL,hv,hfin,hF,hu⟩ := hu
  let D := fun x => ∫ y in (0 : ℝ)..x, v y
  let F := fun x => density k Q t (z + D x) * ‖v x‖
  change IntervalIntegrable F volume 0 L at hF
  change u = ∫ x in (0 : ℝ)..L, F x at hu
  have hcon : ContinuousOn D (Icc 0 L) := by
    simpa only [uIcc_of_le hL] using intervalIntegral.continuousOn_primitive_interval' hv left_mem_uIcc
  have hend : R ≤ ‖D L‖ := by
    have he : z + D L = w := mem_singleton_iff.mp hfin
    rwa [← he, add_sub_cancel_left] at hw
  have hstart : ‖D 0‖ ≤ r := by simpa [D] using hr
  obtain ⟨a,b,ha,hab,hb,hra,hrb,hmid⟩ := crossing_interval hL hcon.norm hstart hend
  have hsub : [[a,b]] ⊆ [[(0 : ℝ),L]] := by
    rw [uIcc_of_le hab, uIcc_of_le hL]
    exact Icc_subset_Icc ha hb
  have hv₁ : IntervalIntegrable v volume 0 a := hv.mono_set (by
    rw [uIcc_of_le ha, uIcc_of_le hL]
    exact Icc_subset_Icc le_rfl (hab.trans hb))
  have hv₂ := hv.mono_set hsub
  have hsize : R-r ≤ ∫ x in a..b, ‖v x‖ := by
    have he : D b - D a = ∫ x in a..b, v x := by
      unfold D
      rw [← intervalIntegral.integral_add_adjacent_intervals hv₁ hv₂, add_sub_cancel_left]
    refine (sub_le_sub hrb hra).trans ((norm_sub_norm_le _ _).trans ?_)
    rw [he]
    exact intervalIntegral.norm_integral_le_integral_norm hab
  refine (mul_le_mul_of_nonneg_left hsize hc).trans ?_
  rw [← intervalIntegral.integral_const_mul, hu]
  apply le_trans _ (intervalIntegral.integral_mono_interval ha hab hb
    (Filter.Eventually.of_forall fun x => mul_nonneg (density_nonneg k Q t (z + D x))
      (norm_nonneg (v x))) hF)
  refine intervalIntegral.integral_mono_on_of_le_Ioo hab (hv₂.norm.const_mul c)
    (hF.mono_set hsub) ?_
  intro x hx
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg (v x))
  apply hd
  · rw [add_sub_cancel_left]
    exact (hmid x hx).1
  · rw [add_sub_cancel_left]
    exact (hmid x hx).2

end HeunSpectralTrees.Geometry
