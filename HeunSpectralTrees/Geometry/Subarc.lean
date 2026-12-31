module

public import HeunSpectralTrees.Geometry.Metric
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! # Restriction and splitting of absolutely continuous comparison arcs -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Set MeasureTheory Polynomial
open scoped Interval

variable {k : ℕ} {Q : Polynomial ℂ} {t z w : ℂ} {L : ℝ} {v : ℝ → ℂ}

def position (z : ℂ) (v : ℝ → ℂ) (x : ℝ) : ℂ :=
  z + ∫ u in (0 : ℝ)..x, v u

def speed (k : ℕ) (Q : Polynomial ℂ) (t z : ℂ) (v : ℝ → ℂ) (x : ℝ) : ℝ :=
  density k Q t (position z v x) * ‖v x‖

theorem position_zero (z : ℂ) (v : ℝ → ℂ) : position z v 0 = z := by simp [position]

theorem position_continuousOn (z : ℂ) (hL : 0 ≤ L)
    (hv : IntervalIntegrable v volume 0 L) :
    ContinuousOn (position z v) (Icc 0 L) := by
  rw [← uIcc_of_le hL]
  exact continuousOn_const.add
    (intervalIntegral.continuousOn_primitive_interval' hv left_mem_uIcc)

theorem subarc_cost (hv : IntervalIntegrable v volume 0 L)
    (hf : IntervalIntegrable (speed k Q t z v) volume 0 L)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    (∫ u in a..b, speed k Q t z v u) ∈
      pathCosts k Q t (position z v a) {position z v b} := by
  have hL := ha.trans (hab.trans hb)
  have hsub : [[a,b]] ⊆ [[(0 : ℝ),L]] := by
    rw [uIcc_of_le hab, uIcc_of_le hL]
    exact Icc_subset_Icc ha hb
  have hv' := (hv.mono_set hsub).comp_add_right a
  have hf' := (hf.mono_set hsub).comp_add_right a
  rw [sub_self] at hv' hf'
  have ht := sub_nonneg.mpr hab
  have hpos (x : ℝ) (hx : x ∈ Icc 0 (b-a)) :
      position (position z v a) (fun u => v (u+a)) x = position z v (x+a) := by
    have hx₁ : a ≤ x+a := le_add_of_nonneg_left hx.1
    have hx₂ : x+a ≤ L := (le_sub_iff_add_le.mp hx.2).trans hb
    have hi₁ : IntervalIntegrable v volume 0 a := hv.mono_set (by
      rw [uIcc_of_le ha, uIcc_of_le hL]
      exact Icc_subset_Icc le_rfl (hab.trans hb))
    have hi₂ : IntervalIntegrable v volume a (x+a) := hv.mono_set (by
      rw [uIcc_of_le hx₁, uIcc_of_le hL]
      exact Icc_subset_Icc ha hx₂)
    unfold position
    rw [intervalIntegral.integral_comp_add_right v a, zero_add, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  have he : EqOn (speed k Q t (position z v a) (fun u => v (u+a)))
      (fun u => speed k Q t z v (u+a)) [[(0 : ℝ), b-a]] := by
    rw [uIcc_of_le ht]
    intro x hx
    unfold speed
    rw [hpos x hx]
  refine ⟨b-a,fun u => v (u+a),ht,hv',?_,?_,?_⟩
  · apply mem_singleton_iff.mpr
    have hh := hpos (b-a) ⟨ht,le_rfl⟩
    rw [sub_add_cancel] at hh
    exact hh
  · exact hf'.congr (he.symm.mono uIoc_subset_uIcc)
  · change _ = ∫ u in (0 : ℝ)..(b-a), speed k Q t (position z v a) (fun u => v (u+a)) u
    rw [intervalIntegral.integral_congr he, intervalIntegral.integral_comp_add_right _ a,
      sub_add_cancel, zero_add]

/-- Any prescribed value of a continuous real coordinate separates a
comparison arc into two admissible pieces whose costs add. -/
theorem split_cost {r : ℝ} (hr : r ∈ pathCosts k Q t z {w})
    {f : ℂ → ℝ} (hf : Continuous f) {c : ℝ} (h₁ : f z ≤ c) (h₂ : c ≤ f w) :
    ∃ (y : ℂ) (u v : ℝ), f y = c ∧ u ∈ pathCosts k Q t z {y} ∧
      v ∈ pathCosts k Q t y {w} ∧ r = u + v := by
  obtain ⟨L,V,hL,hV,hfin,hF,he⟩ := hr
  have hw : position z V L = w := mem_singleton_iff.mp hfin
  change IntervalIntegrable (speed k Q t z V) volume 0 L at hF
  have hcont := hf.comp_continuousOn (position_continuousOn z hL hV)
  have hstart : (f ∘ position z V) 0 ≤ c := by simpa [position_zero] using h₁
  have hend : c ≤ (f ∘ position z V) L := by simpa [hw] using h₂
  obtain ⟨x,hx,hfx⟩ := intermediate_value_Icc hL hcont ⟨hstart,hend⟩
  have hi₁ : IntervalIntegrable (speed k Q t z V) volume 0 x := hF.mono_set (by
    rw [uIcc_of_le hx.1, uIcc_of_le hL]; exact Icc_subset_Icc le_rfl hx.2)
  have hi₂ : IntervalIntegrable (speed k Q t z V) volume x L := hF.mono_set (by
    rw [uIcc_of_le hx.2, uIcc_of_le hL]; exact Icc_subset_Icc hx.1 le_rfl)
  have hs := subarc_cost hV hF le_rfl hx.1 hx.2
  have ht := subarc_cost hV hF hx.1 hx.2 le_rfl
  rw [position_zero] at hs
  rw [hw] at ht
  exact ⟨position z V x,_,_,hfx,hs,ht,
    he.trans (intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂).symm⟩

end HeunSpectralTrees.Geometry
