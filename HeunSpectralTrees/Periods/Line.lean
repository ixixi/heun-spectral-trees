module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith

/-!
# Geometry of the collinear case

The proof works for a collapsed segment as well. Preconnectedness of the
complement only uses convexity and compactness of the omitted set.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open MeasureTheory Metric Set

private theorem outward_ray {K : Set ℂ} (hc : Convex ℝ K)
    {a x : ℂ} (ha : a ∈ K) (hx : x ∉ K) {R : ℝ} (hr : ‖x - a‖ ≤ R) :
    ∃ T : Set ℂ, T ⊆ Kᶜ ∧ x ∈ T ∧ IsPreconnected T ∧ (T ∩ sphere a R).Nonempty := by
  let f := fun s : ℝ => a + s • (x - a)
  have hp : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; exact hx ha))
  refine ⟨f '' Ici 1, ?_, ⟨1, le_rfl, by simp [f]⟩, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩ h
    have ht1 : 1 ≤ t := ht
    have ht0 := zero_lt_one.trans_le ht1
    apply hx
    apply hc.segment_subset ha h
    rw [segment_eq_image']
    refine ⟨t⁻¹, ⟨(inv_pos.mpr ht0).le, inv_le_one_of_one_le₀ ht1⟩, ?_⟩
    dsimp only [f]
    rw [add_sub_cancel_left, inv_smul_smul₀ ht0.ne']
    abel
  · exact isPreconnected_Ici.image _ (by dsimp only [f]; fun_prop)
  · let t := R / ‖x - a‖
    have ht : 1 ≤ t := (one_le_div hp).mpr hr
    refine ⟨f t, ⟨t, ht, rfl⟩, ?_⟩
    rw [mem_sphere, dist_eq_norm]
    dsimp only [f]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans ht)]
    exact div_mul_cancel₀ R hp.ne'

theorem convex_compact_compl {K : Set ℂ} (hc : Convex ℝ K) (ht : IsCompact K) :
    IsPreconnected Kᶜ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simpa using (isPreconnected_univ (α := ℂ))
  obtain ⟨A, hA⟩ := ht.exists_bound_of_continuousOn
    (show ContinuousOn (fun z => z - a) K from (continuous_id.sub continuous_const).continuousOn)
  refine isPreconnected_of_forall_pair ?_
  intro x hx y hy
  let R := max (A + 1) (max ‖x - a‖ ‖y - a‖)
  have hrx : ‖x - a‖ ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hry : ‖y - a‖ ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨S, hS, hxs, hcs, ⟨p, hp, hp'⟩⟩ := outward_ray hc ha hx hrx
  obtain ⟨T, hT, hyt, hct, ⟨q, hq, hq'⟩⟩ := outward_ray hc ha hy hry
  have ho : sphere a R ⊆ Kᶜ := by
    intro z hz h
    have hb : ‖z - a‖ ≤ A := hA z h
    rw [mem_sphere, dist_eq_norm] at hz
    exact (not_lt_of_ge hb) ((lt_add_one A).trans_le ((le_max_left _ _).trans_eq hz.symm))
  have hm := (isConnected_sphere (by simp) a ((norm_nonneg _).trans hrx)).isPreconnected
  exact ⟨(S ∪ sphere a R) ∪ T, union_subset (union_subset hS ho) hT, Or.inl (Or.inl hxs),
    Or.inr hyt, (hcs.union p hp hp' hm).union q (Or.inr hq') hq hct⟩

theorem segment_area_zero (a b : ℂ) : volume (segment ℝ a b) = 0 := by
  let L := affineSpan ℝ ({a, b} : Set ℂ)
  have hL : L ≠ ⊤ := by
    intro h
    have hh : Module.finrank ℝ L.direction ≤ 1 := by
      dsimp [L]
      rw [direction_affineSpan]
      exact (collinear_pair ℝ a b).finrank_le_one
    rw [h, AffineSubspace.direction_top, finrank_top, Complex.finrank_real_complex] at hh
    omega
  have ha : a ∈ L := subset_affineSpan ℝ _ (by simp)
  have hb : b ∈ L := subset_affineSpan ℝ _ (by simp)
  exact measure_mono_null (L.convex.segment_subset ha hb) (Measure.addHaar_affineSubspace volume L hL)

theorem segment_geometry (a b : ℂ) :
    IsCompact (segment ℝ a b) ∧ IsPreconnected (segment ℝ a b)ᶜ ∧
    volume (segment ℝ a b) = 0 := by
  have h : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  exact ⟨h, convex_compact_compl (convex_segment a b) h, segment_area_zero a b⟩

end HeunSpectralTrees.Periods

