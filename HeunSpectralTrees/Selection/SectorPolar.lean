module

public import HeunSpectralTrees.Selection.SectorCoordinate
public import HeunSpectralTrees.Selection.SectorConstant
import Mathlib.Tactic.FieldSimp

/-!
# The exact radial model of a ray in the end chart
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Metric Set Bornology
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ : ℝ → ℂ}

theorem ray_preimage_atTop (hγ : IsShortestRay k Q t γ) {U : ℂ → ℂ}
    (hU : Tendsto U (cobounded ℂ) (cobounded ℂ)) (S : ℝ) :
    ∀ᶠ z in cobounded ℂ, ∀ s, γ s = U z → S < s := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := max S 0)).exists_bound_of_continuousOn
    hγ.2.1.continuousOn
  filter_upwards [(tendsto_norm_cobounded_atTop.comp hU).eventually (eventually_gt_atTop C)]
    with z hz s hs
  by_contra! h
  have he : γ (max s 0) = U z := by
    rcases le_total s 0 with h|h
    · rw [max_eq_right h,hγ.1 _ le_rfl,← hs,hγ.1 _ h]
    rwa [max_eq_left h]
  have hh := hC _ ⟨le_max_right s 0,max_le_max h le_rfl⟩
  rw [he] at hh
  exact hz.not_ge hh

theorem direction_recover {z b : ℂ} (hz : z ≠ 0) (hb : b ≠ 0)
    (h : unitDirection z = unitDirection b) :
    (Real.exp (Real.log ‖z‖ - Real.log ‖b‖) : ℂ) * b = z := by
  have hz' := norm_pos_iff.mpr hz
  have hb' := norm_pos_iff.mpr hb
  rw [Real.exp_sub,Real.exp_log hz',Real.exp_log hb',Complex.ofReal_div]
  rw [unitDirection,unitDirection,div_eq_div_iff
    (Complex.ofReal_ne_zero.mpr hz'.ne') (Complex.ofReal_ne_zero.mpr hb'.ne')] at h
  rw [div_mul_eq_mul_div,div_eq_iff (Complex.ofReal_ne_zero.mpr hb'.ne'),h,mul_comm]

theorem direction_real_mul (z : ℂ) {r : ℝ} (hr : 0 < r) :
    unitDirection ((r:ℂ)*z) = unitDirection z := by
  rw [unitDirection_mul]
  have h : unitDirection (r:ℂ) = 1 := by
    rw [unitDirection,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
      div_self (Complex.ofReal_ne_zero.mpr hr.ne')]
  rw [h,one_mul]

theorem end_radial_iff (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    {U T : ℂ → ℂ} (hU : Tendsto U (cobounded ℂ) (cobounded ℂ))
    (hinv : ∀ᶠ z in cobounded ℂ, U (T z) = z ∧ T (U z) = z)
    (ht : ∀ᶠ s in atTop, T (γ s) = (Real.exp s:ℂ) * terminalCoefficient γ) :
    ∀ᶠ z in cobounded ℂ, U z ∈ range γ ↔ unitDirection z = terminalDirection γ := by
  let b := terminalCoefficient γ
  have hb : b ≠ 0 := (hγ.terminal_limit hk hd hQ hm).1
  have hfar := tendsto_norm_atTop_iff_cobounded.mp (hγ.escape hk hd hQ hm)
  obtain ⟨S,hS⟩ := eventually_atTop.mp (ht.and (hfar.eventually hinv))
  have hs : Tendsto (fun z : ℂ ↦ Real.log ‖z‖ - Real.log ‖b‖) (cobounded ℂ) atTop := by
    apply Filter.tendsto_atTop.2
    intro a
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop).eventually
      (eventually_ge_atTop (a+Real.log ‖b‖))] with z hz
    exact le_sub_iff_add_le.mpr hz
  filter_upwards [ray_preimage_atTop hγ hU S,hinv,hs.eventually (eventually_ge_atTop S),
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (0:ℝ))] with z hz hi hs' hz'
  constructor
  · rintro ⟨s,he⟩
    have h := (hS s (hz s he).le).1
    rw [he,hi.2] at h
    rw [h,direction_real_mul _ (Real.exp_pos s)]
    rfl
  · intro he
    obtain ⟨h₁,h₂,_⟩ := hS _ hs'
    rw [direction_recover (norm_pos_iff.mp hz') hb he] at h₁
    exact ⟨_,h₂.symm.trans (congrArg U h₁)⟩

end HeunSpectralTrees.Selection
