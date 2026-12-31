module

public import HeunSpectralTrees.Geometry.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Distance without a degree condition at infinity -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial MeasureTheory Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ}

theorem plane_pathCosts_nonempty (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t z w : ℂ) :
    (pathCosts k Q t z {w}).Nonempty := by
  by_cases he : w = z
  · subst w
    refine ⟨0, 0, fun _ => 0, le_rfl, ?_, ?_, ?_, ?_⟩ <;> simp
  let L := ‖w - z‖
  let v := (w-z) / (L : ℂ)
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, div_self hL.ne']
  have hv' : z + (L : ℂ) * v = w := by
    unfold v
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hL.ne')]
    ring
  have hi := (density_on_line hk hQ hm t z v hv).integrableOn_isCompact
    (isCompact_Icc (a := (0 : ℝ)) (b := L))
  refine ⟨_, L, fun _ => v, hL.le, intervalIntegrable_const, ?_, ?_, rfl⟩
  · simpa [Complex.real_smul] using hv'
  · simpa only [intervalIntegral.integral_const, sub_zero, Complex.real_smul, hv, mul_one]
      using (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hi

theorem plane_distanceTo_triangle (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t z y w : ℂ) :
    distanceTo k Q t z {w} ≤ distanceTo k Q t z {y} + distanceTo k Q t y {w} := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (plane_pathCosts_nonempty hk hQ hm t z y)
  intro r hr
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  apply le_csInf (plane_pathCosts_nonempty hk hQ hm t y w)
  intro u hu
  rw [sub_le_iff_le_add, add_comm]
  exact distanceTo_le k Q t (concat_cost hr hu)

theorem plane_distanceTo_tendsto_iff (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t z : ℂ)
    {ι : Type*} {l : Filter ι} {f : ι → ℂ} :
    Tendsto (fun i => distanceTo k Q t z {f i}) l (𝓝 0) ↔ Tendsto f l (𝓝 z) := by
  constructor
  · intro hh
    rw [Metric.tendsto_nhds]
    intro ρ hρ
    obtain ⟨δ,hδ,h⟩ := positive_exit_cost k hQ t z hρ
    filter_upwards [hh.eventually (gt_mem_nhds hδ)] with i hi
    rw [dist_eq_norm]
    exact lt_of_not_ge fun hρ' => hi.not_ge
      (le_csInf (plane_pathCosts_nonempty hk hQ hm t z (f i)) (h (f i) hρ'))
  · exact (distanceTo_tendsto_zero hk hQ t z (hm z)).comp

theorem plane_distanceTo_change (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t z w x y : ℂ) :
    |distanceTo k Q t x {y} - distanceTo k Q t z {w}| ≤
      distanceTo k Q t z {x} + distanceTo k Q t w {y} := by
  have h₁ := plane_distanceTo_triangle hk hQ hm t x z y
  have h₂ := plane_distanceTo_triangle hk hQ hm t z w y
  have h₃ := plane_distanceTo_triangle hk hQ hm t z x w
  have h₄ := plane_distanceTo_triangle hk hQ hm t x y w
  rw [distanceTo_symm k Q t x z] at h₁
  rw [distanceTo_symm k Q t y w] at h₄
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem plane_continuous_distanceTo (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t : ℂ) :
    Continuous (fun p : ℂ × ℂ => distanceTo k Q t p.1 {p.2}) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have h₁ := (plane_distanceTo_tendsto_iff hk hQ hm t p.1).mpr
    (continuous_fst.continuousAt (x := p)).tendsto
  have h₂ := (plane_distanceTo_tendsto_iff hk hQ hm t p.2).mpr
    (continuous_snd.continuousAt (x := p)).tendsto
  have hh := h₁.add h₂
  rw [add_zero] at hh
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) hh
  rw [Real.dist_eq]
  exact plane_distanceTo_change hk hQ hm t p.1 p.2 q.1 q.2

end HeunSpectralTrees.Geometry
