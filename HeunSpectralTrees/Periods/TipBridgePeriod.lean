module

public import HeunSpectralTrees.Periods.TipBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The initial contributions subtract on a single regular connecting arc -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t w y v b : ℂ} {F G H C D : ℂ → ℂ} {R : ℝ}

theorem initial_period (hk : 2 ≤ k)
    (hf : TipPatch k Q t R F) (ha : TipCut k t w y C R F G)
    (hb : TipCut k t v b D R F H) :
    ∀ᶠ s in 𝓝 t, (k:ℂ)⁻¹ * etaGerm k t (initialZ k t (G t) (H t))
      (initialY k t (G t) (H t) F) s = D s - C s := by
  have hk' : 0 < k := by omega
  let r := min 1 (R/2)
  have hr : 0 < r := lt_min zero_lt_one (half_pos hf.pos)
  let u := bridge (G t) (H t)
  let z := initialZ k t (G t) (H t)
  let Y := initialY k t (G t) (H t) F
  have h₀ : z 0 = w := by simp [z,initialZ,bridge_start (ha.init_ne hk'),ha.start.1]
  have h₁ : z 1 = v := by simp [z,initialZ,bridge_end (hb.init_ne hk'),hb.start.1]
  have hz := ordinary_initial hk' hf ha hb
  have hc : ContinuousOn (invGap t z) (Icc 0 1) :=
    (hz.continuous.1.sub continuousOn_const).inv₀ (fun x hx => (hz.regular x hx).1)
  obtain ⟨a,ha'⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hA : 0 < max 1 a := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [ha.power,hb.power,ha.period,hb.period,ha.shift hf hk',hb.shift hf hk',
    ball_mem_nhds t (half_pos hf.pos),ball_mem_nhds t (half_pos (pow_pos hr k)),
    ball_mem_nhds t (by positivity : 0 < 1/(2*max 1 a)),hz.shift hk]
    with s gs hs cs ds gs' hs' hsr hsm hsa hi
  let f := shiftedLift k t s z u
  have hu (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : shiftFactor t s z x ∈ slitPlane :=
    transport_slit hA (ball_subset_closedBall hsa) ((ha' x hx).trans (le_max_right _ _))
  have hp (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : f x^k = z x-s :=
    loop_shift_power hk' (hz.regular x hx).1 (by simp [z,initialZ,u])
  have hsmall (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ‖f x‖ < r := by
    rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hk'.ne',← norm_pow,hp x hx]
    rw [mem_ball,dist_eq_norm] at hsm
    have hh : ‖z x-t‖ < r^k/2 := (initialZ_bound hk' ha hb hx).trans_lt (max_lt ha.small hb.small)
    linarith [norm_sub_le (z x-t) (s-t),show ‖z x-t-(s-t)‖ = ‖z x-s‖ by rw [sub_sub_sub_cancel_right]]
  have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : DifferentiableAt ℝ f x :=
    loop_shift_diff k (hz.diff x hx) ((bridge_smooth _ _).differentiable one_ne_zero x)
      (hz.regular x hx).1 (hu x hx)
  have he : shiftedLift k t s z Y = fun x => f x * F (z x) := by
    funext x
    simp only [f,shiftedLift,Y,initialY,u,z]
    ring
  have hi' : Integrable (pathDensity s z (shiftedLift k t s z Y)) pathMeasure :=
    (hi.2.1.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [he] at hi'
  obtain ⟨P,hp₀,hP⟩ := start_eta_primitive hk' (min_le_left (1:ℝ) (R/2)) (min_le_right _ _)
    (F := F) (t := s) (R := R/2) (fun b h => (hf.factor b (by
      rw [mem_ball] at hsr
      rw [mem_closedBall] at h ⊢
      linarith [dist_triangle b s t])).1)
  have hfa : f 0 = G s := by
    rw [gs',show f 0 = u 0 * (1-(s-t)*(z 0-t)⁻¹)^((k:ℂ)⁻¹) from rfl,h₀]
    simp [u,bridge_start (ha.init_ne hk')]
  have hfb : f 1 = H s := by
    rw [hs',show f 1 = u 1 * (1-(s-t)*(z 1-t)⁻¹)^((k:ℂ)⁻¹) from rfl,h₁]
    simp [u,bridge_end (hb.init_ne hk')]
  have hn (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : z x-s ≠ 0 := (hi.1 _ hx).1
  have hva := hn 0 (left_mem_Icc.mpr zero_le_one)
  have hvb := hn 1 (right_mem_Icc.mpr zero_le_one)
  rw [h₀] at hva
  rw [h₁] at hvb
  have hga : ‖G s‖ < r := hfa ▸ hsmall 0 (left_mem_Icc.mpr zero_le_one)
  have hgb : ‖H s‖ < r := hfb ▸ hsmall 1 (right_mem_Icc.mpr zero_le_one)
  have he' : etaGerm k t z Y s =
      ∫ x, pathDensity s z (shiftedLift k t s z Y) x ∂pathMeasure := by
    rw [hi.2.2,intervalIntegral.integral_of_le zero_le_one,← restrict_Ioo_eq_restrict_Ioc]
    rfl
  change (k:ℂ)⁻¹ * etaGerm k t z Y s = _
  rw [he',he,loop_primitive_integral hk' (fun x hx => hz.diff x (Ioo_subset_Icc_self hx)) hd hp
    (fun x hx => hn x (Ioo_subset_Icc_self hx)) hsmall hP hi',hfa,hfb,
    cs,ds,tipC_eq hk' hva,tipC_eq hk' hvb,start_eta_integral gs hga hp₀ hP,
    start_eta_integral hs hgb hp₀ hP]

end HeunSpectralTrees.Periods
