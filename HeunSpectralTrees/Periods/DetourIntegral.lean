module

public import HeunSpectralTrees.Periods.DetourDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating the radial primitive before and after transport -/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {t s v : ℂ} {F : ℂ → ℂ} {x : ℝ}

theorem path_interval {G : ℝ → ℂ} :
    IntervalIntegrable G volume 0 1 ↔ Integrable G pathMeasure := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc, pathMeasure]

theorem detour_integrable (hk : 2 ≤ k) (hv : ‖v‖ = 1) (hb : v ^ 2 ≠ 1) (ht : t ≠ 0)
    (hR : ∀ x ∈ Icc (0 : ℝ) 1, rootRegion k Q (detourW k v t x))
    (hd : DifferentiableOn ℂ (radialDensity k Q t) (ball 0 2)) :
    Integrable (pathDensity t (detourZ k v t) (detourY k Q v t)) pathMeasure := by
  have he : MapsTo (fun u : ℝ => chord v u) (Icc 0 1) (ball (0 : ℂ) 2) := by
    intro u hu
    rw [mem_ball, dist_zero_right]
    exact (chord_norm_le hv hb hu).trans_lt (by norm_num)
  have hc : Continuous (chord v) := continuous_iff_continuousAt.mpr fun u =>
    (chord_analytic v u).continuousAt
  have ha : Continuous (deriv (chord v)) := continuous_iff_continuousAt.mpr fun u =>
    (chord_analytic v u).deriv.continuousAt
  have hi : IntervalIntegrable (fun u : ℝ =>
      (k : ℂ) * (radialDensity k Q t (chord v u) * deriv (chord v) u)) volume 0 1 :=
    (continuousOn_const.mul ((hd.continuousOn.comp
      (hc.comp Complex.continuous_ofReal).continuousOn he).mul
        (ha.comp Complex.continuous_ofReal).continuousOn)).intervalIntegrable_of_Icc zero_le_one
  apply path_interval.mp
  apply hi.congr_uIoo
  rw [uIoo_of_le zero_le_one]
  intro u hu
  have he' := detour_differential hk hv hb ht ht hu (hR _ (mem_Icc_of_Ioo hu))
    (by simp [chordShift])
  have hS : movedChord k v t t = chord v := by ext; simp [movedChord, chordShift]
  have hY : shiftedLift k t t (detourZ k v t) (detourY k Q v t) = detourY k Q v t := by
    ext; simp [shiftedLift, shiftFactor]
  rw [hS, hY] at he'
  dsimp only
  rw [he', mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega : k ≠ 0))]

theorem detour_end_primitive (ht : t ≠ 0) {a : ℝ} (ha : chord v a ^ k = 1)
    (hne : chord v a ≠ 0) (hm : ‖chord v a‖ < 2)
    (hF : ∀ u : ℂ, ‖u‖ < 2 → HasDerivAt F (radialDensity k Q s u) u) :
    Tendsto (fun u : ℝ => F (movedChord k v t s u)) (𝓝 a) (𝓝 (F (chord v a))) := by
  have hs : chordShift k v t s a ∈ Complex.slitPlane := by simp [chordShift,detourW,ha]
  have hh := (movedChord_analytic ht hne hs).continuousAt.tendsto.comp
    (Complex.continuous_ofReal.tendsto a)
  rw [movedChord_end k v t s a ha] at hh
  exact (hF _ hm).continuousAt.tendsto.comp hh

theorem detour_integral (hk : 2 ≤ k) (hv : ‖v‖ = 1) (hb : v ^ 2 ≠ 1)
    (hb' : (v^2)^k = 1) (ht : t ≠ 0) (hs : s ≠ 0)
    (hR : ∀ x ∈ Icc (0 : ℝ) 1, rootRegion k Q (detourW k v t x))
    (hshift : ∀ x ∈ Ioo (0 : ℝ) 1, ‖1 - chordShift k v t s x‖ ≤ 1/2)
    (hF : ∀ u : ℂ, ‖u‖ < 2 → HasDerivAt F (radialDensity k Q s u) u)
    (hi : Integrable (pathDensity s (detourZ k v t)
      (shiftedLift k t s (detourZ k v t) (detourY k Q v t))) pathMeasure) :
    (k : ℂ)⁻¹ * (∫ x, pathDensity s (detourZ k v t)
      (shiftedLift k t s (detourZ k v t) (detourY k Q v t)) x ∂pathMeasure) =
    F 1 - F (v^2) := by
  let g := fun u : ℝ => (k : ℂ)⁻¹ * pathDensity s (detourZ k v t)
    (shiftedLift k t s (detourZ k v t) (detourY k Q v t)) u
  have hd (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun a : ℝ => F (movedChord k v t s a)) (g u) u := by
    have hm := hshift u hu
    have hl : chordShift k v t s u ∈ Complex.slitPlane := by
      apply Complex.ball_one_subset_slitPlane
      rw [mem_ball, dist_comm, dist_eq_norm]
      linarith
    have hh := movedChord_analytic ht (chord_ne_zero hv hb hu) hl
    have h₁ := hF _ (movedChord_norm hk (chord_norm_lt hv hb hu).le hm)
    apply (h₁.comp (u : ℂ) hh.differentiableAt.hasDerivAt).comp_ofReal.congr_deriv
    exact detour_differential hk hv hb ht hs hu (hR _ (mem_Icc_of_Ioo hu)) hl
  have h₀ := detour_end_primitive (k := k) (v := v) (a := 0) ht
    (by simpa only [Complex.ofReal_zero, chord_zero] using hb')
    (by simp [norm_ne_zero_iff.mp (ne_of_eq_of_ne hv one_ne_zero)]) (by simp [norm_pow,hv]) hF
  have h₁ := detour_end_primitive (k := k) (v := v) (a := 1) ht (by simp) (by simp) (by simp) hF
  have hi' : IntervalIntegrable g volume 0 1 := path_interval.mpr (hi.const_mul _)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd hi'
    (h₀.mono_left nhdsWithin_le_nhds) (h₁.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc,
    Complex.ofReal_one, Complex.ofReal_zero, chord_one, chord_zero] at he
  rw [← integral_const_mul]
  exact he

end HeunSpectralTrees.Periods
