module

public import HeunSpectralTrees.Selection.ChartPath
public import HeunSpectralTrees.Selection.ChartPuncture
import Mathlib.Tactic.FieldSimp

/-!
# A punctured Holder estimate for the potential
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Set Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t x y z : ℂ} {H : ℂ → ℝ}

theorem chord_bound {p B : ℝ} (hp : -1 < p) (hp' : p ≤ 0) (hB : 0 < B)
    (hρ : ∀ u ∈ segment ℝ x y, density k Q t u ≤ B * ‖u-z‖ ^ p)
    (hc : ∀ u ∈ segment ℝ x y, ContinuousAt H u)
    (hl : ∀ u ∈ segment ℝ x y, ∀ᶠ v in 𝓝 u, dist (H u) (H v) ≤ distanceTo k Q t u {v}) :
    dist (H x) (H y) ≤ B * (2 * dist y x ^ (p+1) / (p+1)) := by
  have hp₁ : 0 < p+1 := by linarith
  by_cases he : y = x
  · subst y
    rw [dist_self]
    positivity
  let L := ‖y-x‖
  let v := (y-x) / (L : ℂ)
  let σ := position x (fun _ ↦ v)
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, div_self hL.ne']
  have hσ (s : ℝ) : σ s = x + (s:ℂ)*v := by simp [σ,position,Complex.real_smul]
  have hfin : σ L = y := by
    rw [hσ]
    unfold v
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hL.ne')]
    ring
  have hseg (s : ℝ) (hs : s ∈ Icc (0:ℝ) L) : σ s ∈ segment ℝ x y := by
    rw [segment_eq_image']
    refine ⟨s/L,⟨div_nonneg hs.1 hL.le,(div_le_one hL).mpr hs.2⟩,?_⟩
    change x + (s / L) • (y-x) = _
    rw [hσ,Complex.real_smul,Complex.ofReal_div,div_mul_eq_mul_div,mul_div_assoc]
  let f := speed k Q t x (fun _ ↦ v)
  have hf (s : ℝ) : f s = density k Q t (x+(s:ℂ)*v) := by
    change density k Q t (σ s) * ‖v‖ = _
    rw [hv,mul_one,hσ]
  have hf' : Measurable f := by
    rw [funext hf]
    have hq : Measurable (fun s : ℝ ↦ Q.eval (x+(s:ℂ)*v)) :=
      (Q.continuous.comp (show Continuous (fun s : ℝ ↦ x+(s:ℂ)*v) by fun_prop)).measurable
    unfold density
    fun_prop
  obtain ⟨hi,hint⟩ := single_chord_bound x v z hv hL.le hp hp'
  obtain ⟨hi',hle⟩ := interval_comparison hL.le hf'
    (fun s ↦ by rw [hf]; exact density_nonneg _ _ _ _) (hi.const_mul B)
    (fun s hs ↦ by
      have h := hρ _ (hseg s ⟨hs.1.le,hs.2.le⟩)
      rw [hσ] at h
      rw [hf]; exact h)
  have h := path_bound (H := H) hL.le intervalIntegrable_const hi'
    (fun s hs ↦ hc _ (hseg s hs)) (fun s hs ↦ hl _ (hseg s hs))
  change dist (H x) (H (σ L)) ≤ _ at h
  rw [hfin] at h
  rw [intervalIntegral.integral_const_mul] at hle
  rw [dist_eq_norm y x]
  exact h.trans (hle.trans (mul_le_mul_of_nonneg_left hint hB.le))

theorem holder_at_mark (hk : 0 < k) (hQ : Q ≠ 0) (hm : Q.rootMultiplicity z < k)
    (hl : ∀ᶠ u in 𝓝[≠] z, ContinuousAt H u ∧
      ∀ᶠ v in 𝓝 u, dist (H u) (H v) ≤ distanceTo k Q t u {v}) :
    Tendsto H (𝓝[≠] z) (𝓝 (limUnder (𝓝[≠] z) H)) := by
  let a := 1 / (k : ℝ)
  let p := -((Q.rootMultiplicity z : ℝ) * a)
  have ha : 0 ≤ a := by unfold a; positivity
  have hp : 0 < p + 1 := chord_exponent_pos hk hm
  have hp' : p ≤ 0 := neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) ha)
  obtain ⟨P,hP,hpP⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ z
  have hn : P.eval z ≠ 0 := fun h ↦ hpP (dvd_iff_isRoot.mpr h)
  let g := fun w : ℂ ↦ ‖w-t‖ ^ a / ‖P.eval w‖ ^ a
  have hg : ContinuousAt g z := by
    have h₁ : Continuous (fun w : ℂ ↦ ‖w-t‖ ^ a) :=
      (continuous_id.sub continuous_const).norm.rpow_const fun _ ↦ Or.inr ha
    have h₂ : Continuous (fun w : ℂ ↦ ‖P.eval w‖ ^ a) :=
      P.continuous.norm.rpow_const fun _ ↦ Or.inr ha
    exact h₁.continuousAt.div h₂.continuousAt
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _).ne'
  let B := g z + 1
  have hB : 0 < B := by unfold B g; positivity
  have hbound : ∀ᶠ u in 𝓝 z, g u < B := hg.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨R,hR,hreg⟩ := Metric.eventually_nhds_iff_ball.mp
    (hbound.and (eventually_nhdsWithin_iff.mp hl))
  apply punctured_limit
  intro ε hε
  let φ := fun r : ℝ ↦ B * (2 * (r+r) ^ (p+1) / (p+1))
  have hφ : Continuous φ := by unfold φ; fun_prop (disch := exact Or.inr hp.le)
  have hφ₀ : φ 0 = 0 := by simp [φ,Real.zero_rpow hp.ne']
  have hsmall : ∀ᶠ r in 𝓝[>] (0:ℝ), φ r < ε :=
    hφ.continuousWithinAt.eventually (gt_mem_nhds (show φ 0 < ε by rwa [hφ₀]))
  obtain ⟨r,hr',hrR⟩ := (hsmall.and (Ioo_mem_nhdsGT hR)).exists
  refine ⟨r,hrR.1,?_⟩
  intro x hx y hy hz
  have hseg := (convex_ball z r).segment_subset hx hy
  have h (u : ℂ) (hu : u ∈ segment ℝ x y) := hreg u (ball_subset_ball hrR.2.le (hseg hu))
  have hne (u : ℂ) (hu : u ∈ segment ℝ x y) : u ≠ z := fun e ↦ hz (e ▸ hu)
  have hρ (u : ℂ) (hu : u ∈ segment ℝ x y) : density k Q t u ≤ B * ‖u-z‖ ^ p := by
    rw [density_at_factor hP]
    exact mul_le_mul_of_nonneg_right (h u hu).1.le (Real.rpow_nonneg (norm_nonneg _) _)
  refine (chord_bound (by linarith : -1 < p) hp' hB hρ
    (fun u hu ↦ ((h u hu).2 (hne u hu)).1)
    (fun u hu ↦ ((h u hu).2 (hne u hu)).2)).trans_lt ?_
  refine lt_of_le_of_lt ?_ hr'
  have hlen := (dist_triangle_right y x z).trans (add_le_add (mem_ball.mp hy).le (mem_ball.mp hx).le)
  unfold φ
  gcongr

end HeunSpectralTrees.Selection
