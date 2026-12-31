module

public import HeunSpectralTrees.Geometry.EndExtension
public import HeunSpectralTrees.Geometry.RelativeEnd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The asymptotic height of an end extension -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t w z : ℂ} {P G : ℂ → ℂ} {r ρ s : ℝ}

theorem EndPatch.extension_limit (h : EndPatch k Q t P G r ρ) (hr : 0 < r)
    (hw : w ∈ ball (0:ℂ) ρ) (hn : w ≠ 0) :
    Tendsto (fun x : ℝ => endExtension G w x / (Real.exp x:ℂ)) atTop (𝓝 w⁻¹) := by
  let W := fun x : ℝ => w * Complex.exp (-(x:ℂ))
  have ht : Tendsto W atTop (𝓝 0) := by
    have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    simpa only [Function.comp_def,Complex.ofReal_exp,Complex.ofReal_neg,
      Complex.ofReal_zero,mul_zero,W] using hh.const_mul w
  have hg := (h.2.2.2 _ (mem_ball_self (pos_of_mem_ball hw))).1.continuousAt.tendsto.comp ht
  rw [h.2.1] at hg
  have hp := (h.2.2.1 _ (mem_ball_self hr)).1.continuousAt.tendsto.comp hg
  rw [h.1] at hp
  have he := (Complex.continuous_exp.continuousAt.tendsto.comp hp).div_const w
  rw [Complex.exp_zero,one_div] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  have hW : G (W x) * Complex.exp (P (G (W x))) = w * (Real.exp x:ℂ)⁻¹ := by
    have eq : endMap P (G (W x)) = W x :=
      (h.2.2.2 _ (end_shrink hw (show 0 ≤ (x:ℂ).re by simpa using hx))).2.1
    exact eq.trans (by unfold W; rw [Complex.exp_neg,Complex.ofReal_exp])
  have hne : G (W x) ≠ 0 :=
    h.inverse_ne_zero (end_shrink hw (show 0 ≤ (x:ℂ).re by simpa using hx))
      (mul_ne_zero hn (Complex.exp_ne_zero _))
  have hexp := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
  change Complex.exp (P (G (W x))) / w = (G (W x))⁻¹ / (Real.exp x:ℂ)
  field_simp at hW ⊢
  exact hW

theorem asymptotic_height {γ : ℝ → ℂ} {a : ℂ} (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (t : ℂ) (ha : a ≠ 0)
    (hγ : Tendsto (fun s : ℝ => γ s / (Real.exp s:ℂ)) atTop (𝓝 a)) :
    Tendsto (fun s => ‖γ s‖) atTop atTop ∧
    Tendsto (fun s => endHeight k Q t (γ s)-s) atTop (𝓝 (Real.log ‖a‖)) := by
  have he : Tendsto (fun s => ‖γ s‖) atTop atTop := by
    refine (hγ.norm.pos_mul_atTop (norm_pos_iff.mpr ha) Real.tendsto_exp_atTop).congr' ?_
    exact Eventually.of_forall fun s => by
      change ‖γ s / (Real.exp s:ℂ)‖ * Real.exp s = ‖γ s‖
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
        div_mul_cancel₀ _ (Real.exp_pos _).ne']
  have h := (endHeight_difference_log hk hd hQ t he).add (hγ.norm.log (norm_ne_zero_iff.mpr ha))
  rw [zero_add] at h
  refine ⟨he,h.congr' ?_⟩
  filter_upwards [he.eventually (eventually_gt_atTop 0)] with s hs
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Real.log_div hs.ne' (Real.exp_pos _).ne',Real.log_exp]
  linarith

theorem EndPatch.compare (h : EndPatch k Q t P G r ρ) (hr : 0 < r)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hz : z ≠ 0) (hz' : z⁻¹ ∈ ball (0:ℂ) r)
    (hc : distanceTo k Q t t {z} ≤ s) :
    -Real.log ‖endMap P z⁻¹‖ - s ≤ metricHeight k Q t := by
  let w := endMap P z⁻¹
  have hw : w ∈ ball (0:ℂ) ρ := (h.2.2.1 _ hz').2.2.2
  have hn : w ≠ 0 := mul_ne_zero (inv_ne_zero hz) (Complex.exp_ne_zero _)
  obtain ⟨he,hh⟩ := asymptotic_height hk hd hQ t (inv_ne_zero hn)
    (h.extension_limit hr hw hn)
  rw [norm_inv,Real.log_inv] at hh
  obtain ⟨L,hL⟩ := (eventually_regularLevel hk hd hQ t).exists
  have h₀ : endExtension G w 0 = z := by
    rw [endExtension,neg_zero,Complex.exp_zero,mul_one,(h.2.2.1 _ hz').2.2.1,inv_inv]
  have h₁ := hh.sub_const s
  apply le_of_tendsto h₁
  filter_upwards [he.eventually (eventually_ge_atTop (endRadius Q t)),eventually_ge_atTop 0,
    hh.eventually (lt_mem_nhds (show -Real.log ‖w‖ - 1 < -Real.log ‖w‖ by linarith)),
    eventually_ge_atTop (L + Real.log ‖w‖ + 1)] with u hu hu' hv hv'
  let y := endExtension G w u
  have hhigh : L ≤ endHeight k Q t y := by
    change -Real.log ‖w‖ - 1 < endHeight k Q t y - u at hv
    linarith
  have hlow := hL.1.lower hhigh hk hd hm (Or.inl (show t=t from rfl))
    (show y ∈ highLevel k Q t (endHeight k Q t y) from ⟨hu,rfl⟩)
  have hcost : distanceTo k Q t z {y} ≤ u := by
    have hh' := h.extend_cost hk hd hQ hw hn le_rfl hu'
    rwa [Complex.ofReal_zero,h₀,sub_zero] at hh'
  change endHeight k Q t y - u - s ≤ _
  rw [hL.height hk hd hQ hm]
  unfold levelCost
  linarith [distanceTo_triangle hk hd hm t t z y]

end HeunSpectralTrees.Geometry
