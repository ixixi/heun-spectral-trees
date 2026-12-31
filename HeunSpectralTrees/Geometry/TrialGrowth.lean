module

public import HeunSpectralTrees.Geometry.TipScale
public import HeunSpectralTrees.Geometry.Terminal
public import HeunSpectralTrees.Geometry.InnerMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform power growth of a minimizing ray from a cancelled tip -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {t : ℂ} {γ : ℝ → ℂ}

theorem bounded_between_ends {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Ioi 0))
    (h₁ : Tendsto f (𝓝[>] 0) (𝓝 a)) (h₂ : Tendsto f atTop (𝓝 b)) :
    ∃ C > (0:ℝ), ∀ s > 0, f s ≤ C := by
  obtain ⟨r,hr,h₃⟩ := Metric.mem_nhdsWithin_iff.mp
    (h₁.eventually (gt_mem_nhds (lt_add_one a)))
  obtain ⟨R,h₄⟩ := eventually_atTop.1 (h₂.eventually (gt_mem_nhds (lt_add_one b)))
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := r) (b := R)).bddAbove_image
    (hf.mono fun _ h => hr.trans_le h.1)
  let C := max (max (a+1) (b+1)) (max D 1)
  have h₅ : a+1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h₆ : b+1 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h₇ : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨C,zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _)),?_⟩
  intro s hs
  rcases lt_or_ge s r with h|h
  · exact (show f s < a+1 from h₃ ⟨by rwa [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hs],hs⟩).le.trans h₅
  rcases le_total R s with h'|h'
  · exact (h₄ _ h').le.trans h₆
  exact (hD (mem_image_of_mem f (show s ∈ Icc r R from ⟨h,h'⟩))).trans h₇

theorem IsShortestRay.growth_at_infinity (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (p : ℝ) :
    Tendsto (fun s : ℝ => s^p/‖γ s-t‖) atTop (𝓝 0) := by
  obtain ⟨hn,ht,_⟩ := hγ.terminal_limit hk hd hQ hm
  have h₁ : Tendsto (fun s => (γ s-t)/(Real.exp s:ℂ)) atTop (𝓝 (terminalCoefficient γ)) := by
    have h := (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_exp_atTop.inv_tendsto_atTop
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero,mul_zero,sub_zero,sub_div,
      div_eq_mul_inv,Pi.inv_apply,sub_mul] using! ht.sub (h.const_mul t)
  have h₂ := (tendsto_exp_div_rpow_atTop p).inv_tendsto_atTop.div h₁.norm (norm_ne_zero_iff.mpr hn)
  rw [zero_div] at h₂
  refine h₂.congr' ?_
  filter_upwards with s
  rw [Pi.div_apply,Pi.inv_apply,inv_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos s),
    div_div_div_cancel_right₀ (Real.exp_pos s).ne']

theorem collisionExponent_eq (hk : 0 < k) (hn : m+n=k+1) :
    collisionExponent k m = (n:ℝ)/k := by
  have ht : (m:ℝ)+n=k+1 := by exact_mod_cast hn
  have hp : (k:ℝ) ≠ 0 := by positivity
  unfold collisionExponent
  field_simp
  linarith

theorem IsShortestRay.trial_growth (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hm : m < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (h : Q = (X-C t)^m*P) (hp : P.eval t ≠ 0) :
    ∃ C > (0:ℝ), ∀ s > 0, s^(collisionExponent k m)⁻¹/‖γ s-t‖ ≤ C := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show m ≤ k+1 by omega)
  obtain ⟨a,ha,_,hl⟩ := hγ.tip_coefficient hk hd hQ hM h hp hn.symm (by omega)
  rw [collisionExponent_eq hk hn.symm,inv_div]
  refine bounded_between_ends (a := ‖a‖⁻¹) ?_ ?_ (hγ.growth_at_infinity hk hd hQ hM _)
  · exact (continuousOn_id.rpow_const (fun _ _ => Or.inr (by positivity))).div
      (hγ.2.1.sub continuous_const).norm.continuousOn
      (fun _ hx => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hγ.regular hk hd hM hx).1))
  · refine (hl.norm.inv₀ (norm_ne_zero_iff.mpr ha)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [tipPosition,tipScale,norm_div,inv_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (le_of_lt hs) _)]

end HeunSpectralTrees.Geometry
