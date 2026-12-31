module

public import HeunSpectralTrees.Geometry.Metric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Reversing finite arcs in the moving metric -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Set MeasureTheory Polynomial
open scoped Interval

variable {k : ℕ} {Q : Polynomial ℂ} {t z w : ℂ}

theorem reverse_position {v : ℝ → ℂ} {L x : ℝ} (hL : 0 ≤ L)
    (hv : IntervalIntegrable v volume 0 L)
    (hfin : z + (∫ u in (0 : ℝ)..L, v u) = w) (hx : x ∈ Icc 0 L) :
    w + (∫ u in (0 : ℝ)..x, -v (L-u)) = z + ∫ u in (0 : ℝ)..(L-x), v u := by
  have hs : 0 ≤ L-x := sub_nonneg.mpr hx.2
  have ht : L-x ≤ L := sub_le_self _ hx.1
  have h₁ : IntervalIntegrable v volume 0 (L-x) :=
    hv.mono_set (by rw [uIcc_of_le hs, uIcc_of_le hL]; exact Icc_subset_Icc le_rfl ht)
  have h₂ : IntervalIntegrable v volume (L-x) L :=
    hv.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hL]; exact Icc_subset_Icc hs le_rfl)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left v L,
    sub_zero, ← hfin, ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  abel

theorem reverse_cost {r : ℝ} (h : r ∈ pathCosts k Q t z {w}) :
    r ∈ pathCosts k Q t w {z} := by
  obtain ⟨L, v, hL, hv, hfin, hf, heq⟩ := h
  have hw : z + (∫ u in (0 : ℝ)..L, v u) = w := mem_singleton_iff.mp hfin
  let F := fun x : ℝ => density k Q t (z + ∫ u in (0 : ℝ)..x, v u) * ‖v x‖
  let G := fun x : ℝ => density k Q t (w + ∫ u in (0 : ℝ)..x, -v (L-u)) * ‖-v (L-x)‖
  have hfg : EqOn G (fun x => F (L-x)) [[(0 : ℝ), L]] := by
    rw [uIcc_of_le hL]
    intro x hx
    unfold G F
    rw [reverse_position hL hv hw hx, norm_neg]
  refine ⟨L, fun x => -v (L-x), hL, ?_, ?_, ?_, ?_⟩
  · simpa using! (hv.comp_sub_left L).symm.neg
  · apply mem_singleton_iff.mpr
    rw [reverse_position hL hv hw (right_mem_Icc.mpr hL), sub_self]
    simp
  · change IntervalIntegrable G volume 0 L
    have hi : IntervalIntegrable (fun x => F (L-x)) volume 0 L := by
      change IntervalIntegrable F volume 0 L at hf
      simpa using (hf.comp_sub_left L).symm
    exact hi.congr (hfg.symm.mono uIoc_subset_uIcc)
  · change r = ∫ x in (0 : ℝ)..L, G x
    rw [intervalIntegral.integral_congr hfg, intervalIntegral.integral_comp_sub_left F L,
      sub_self, sub_zero]
    exact heq

theorem distanceTo_symm (k : ℕ) (Q : Polynomial ℂ) (t z w : ℂ) :
    distanceTo k Q t z {w} = distanceTo k Q t w {z} := by
  have he : pathCosts k Q t z {w} = pathCosts k Q t w {z} :=
    Set.ext fun _ => ⟨reverse_cost, reverse_cost⟩
  rw [distanceTo, distanceTo, he]

end HeunSpectralTrees.Geometry
