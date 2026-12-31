module

public import HeunSpectralTrees.Geometry.Shortcut
public import HeunSpectralTrees.Geometry.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Shortest rays avoid every other finite tip -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t z : ℂ} {γ : ℝ → ℂ}

/-- The continuous factor in the density at a root is positive away
from the moving mark. The same bypass constants work at every
sufficiently small radius and for every pair on the circle. -/
theorem root_shortcut (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (ht : z ≠ t) (hz : Q.eval z = 0) :
    ∃ ε > (0 : ℝ), ∀ R : ℝ, 0 < R → R < ε → ∀ x y : ℂ, ‖x-z‖ = R → ‖y-z‖ = R →
      distanceTo k Q t x {y} < distanceTo k Q t x {z} + distanceTo k Q t z {y} := by
  have hQ : Q ≠ 0 := by intro h; simp [h] at hd
  let a := 1 / (k : ℝ)
  let p := -((Q.rootMultiplicity z : ℝ) * a)
  have ha : 0 < a := by unfold a; positivity
  have hp : -1 < p := by
    have h : 0 < p+1 := chord_exponent_pos hk (hm z)
    linarith
  have hp' : p < 0 := neg_neg_of_pos (mul_pos
    (by exact_mod_cast (rootMultiplicity_pos hQ).mpr (show Q.IsRoot z from hz)) ha)
  obtain ⟨P,hP,hpP⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ z
  have hn : P.eval z ≠ 0 := fun h => hpP (dvd_iff_isRoot.mpr h)
  let g := fun w : ℂ => ‖w - t‖ ^ a / ‖P.eval w‖ ^ a
  have hg (x) (hx : P.eval x ≠ 0) : ContinuousAt g x := by
    have h₁ : Continuous (fun w : ℂ => ‖w - t‖ ^ a) :=
      (continuous_id.sub continuous_const).norm.rpow_const fun _ => Or.inr ha.le
    have h₂ : Continuous (fun w : ℂ => ‖P.eval w‖ ^ a) :=
      P.continuous.norm.rpow_const fun _ => Or.inr ha.le
    exact h₁.continuousAt.div h₂.continuousAt
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _).ne'
  have hgz : 0 < g z := div_pos
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ht)) _)
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _)
  obtain ⟨d,A,B,hd₀,hd',hA,hA',hB',hsave⟩ := bypass_constants hp hp' hgz
  obtain ⟨ε,hε,hnear⟩ := Metric.eventually_nhds_iff.mp
    ((P.continuous.continuousAt.eventually_ne hn).and
      ((hg z hn).eventually (Ioo_mem_nhds hA' hB')))
  refine ⟨ε,hε,fun R hR hR' x y hx hy =>
    shortcut hk hd hm hp hp' hd₀ hd' hR hx hy hA (hgz.trans hB') hsave ?_⟩
  intro w hw hw'
  obtain ⟨h₁,h₂,h₃⟩ := hnear (show dist w z < ε by rw [dist_eq_norm]; exact hw'.trans_lt hR')
  have he : density k Q t = fun u => g u * ‖u-z‖ ^ p :=
    funext (density_at_factor hP k t)
  rw [he]
  exact ⟨(hg _ h₁).mul ((continuousAt_id.sub continuousAt_const).norm.rpow_const
      (Or.inl hw.ne')),
    mul_le_mul_of_nonneg_right h₂.le (Real.rpow_nonneg (norm_nonneg _) _),
    mul_le_mul_of_nonneg_right h₃.le (Real.rpow_nonneg (norm_nonneg _) _)⟩

/-- This conclusion includes rays starting at a multiple root after
cancellation. No other root lies on the open ray. -/
theorem IsShortestRay.regular (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) {s : ℝ} (hs : 0 < s) :
    γ s ≠ t ∧ Q.eval (γ s) ≠ 0 := by
  have ht : γ s ≠ t := fun h => hs.ne (hγ.injOn (show (0:ℝ) ∈ Ici 0 from le_rfl) hs.le
    ((hγ.1 0 le_rfl).trans h.symm))
  refine ⟨ht,fun h => ?_⟩
  obtain ⟨ε,hε,hshort⟩ := root_shortcut hk hd hm ht h
  let f := fun u => ‖γ u - γ s‖
  have hc : Continuous f := (hγ.2.1.sub continuous_const).norm
  have h₀ : 0 < f 0 := norm_pos_iff.mpr (sub_ne_zero.mpr fun he =>
    ht (he.symm.trans (hγ.1 0 le_rfl)))
  have hs₁ : s < s+1 := lt_add_one _
  have h₁ : 0 < f (s+1) := norm_pos_iff.mpr (sub_ne_zero.mpr fun he =>
    hs₁.ne (hγ.injOn hs.le (hs.le.trans hs₁.le) he.symm))
  obtain ⟨R,hR,hR'⟩ := exists_between (lt_min hε (lt_min h₀ h₁))
  obtain ⟨hRε,hR''⟩ := lt_min_iff.mp hR'
  obtain ⟨hR₀,hR₁⟩ := lt_min_iff.mp hR''
  have hz : f s = 0 := by simp [f]
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc' hs.le hc.continuousOn
    ⟨hz.trans_le hR.le,hR₀.le⟩
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc hs₁.le hc.continuousOn
    ⟨hz.trans_le hR.le,hR₁.le⟩
  have hbad := hshort R hR hRε (γ r) (γ u) hr' hu'
  rw [hγ.2.2.1 _ _ hr.1 (hr.2.trans hu.1),hγ.2.2.1 _ _ hr.1 hr.2,
    hγ.2.2.1 _ _ hs.le hu.1] at hbad
  linarith

end HeunSpectralTrees.Geometry
