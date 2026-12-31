module

public import HeunSpectralTrees.Geometry.TipArcRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison with the vanishing radial scale -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}

open scoped Real
variable {B r x y : ℝ} {U : Set ℝ} {A : ℝ → ℝ}

def tipAngularBound (k m : ℕ) (P : Polynomial ℂ) (ξ : ℂ) : ℝ :=
  tipRate k m / ‖P.eval ξ‖ ^ (1/(k:ℝ))

def tipVariationScale (k m : ℕ) (r : ℝ) : ℝ :=
  r ^ collisionExponent k m * (1 + Real.log (1/r))

theorem tipVariationScale_zero (hk : 0 < k) (hm : m < k) :
    Tendsto (tipVariationScale k m) (𝓝[>] 0) (𝓝 0) := by
  have ha := collisionExponent_pos hk hm
  have h₁ := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).rpow_const
    (p := collisionExponent k m) (Or.inr ha.le)
  rw [Real.zero_rpow ha.ne'] at h₁
  have h₂ := h₁.sub (tendsto_log_mul_rpow_nhdsGT_zero ha)
  rw [sub_zero] at h₂
  apply h₂.congr'
  filter_upwards with r
  simp only [id_eq,tipVariationScale,one_div,Real.log_inv]
  ring

theorem RootInput.circle_rate (H : RootInput k m Q P ξ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < tipAngularBound k m P ξ * tipVariationScale k m r ∧
      CircleRate k Q ξ r (tipAngularBound k m P ξ * tipVariationScale k m r) := by
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhdsWithin_iff.mp H.angular_rate
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (lt_min hR zero_lt_one))] with r h₁ h₂
  have h₃ : 0 < r := h₁
  have h₄ := lt_min_iff.mp (show r < min R 1 from h₂)
  have h₅ : 0 < Real.log (1/r) := Real.log_pos ((one_lt_div h₃).mpr h₄.2)
  have ht := tipRate_pos k m
  have hp := Real.rpow_pos_of_pos (norm_pos_iff.mpr H.hp) (1/(k:ℝ))
  refine ⟨by unfold tipAngularBound tipVariationScale; positivity,?_⟩
  intro θ hn
  have hb := norm_polar h₃ θ
  obtain ⟨f,hf,hf',he⟩ := hr (a := (r:ℂ)*phase θ)
    ⟨by rw [mem_ball,dist_zero_right,hb]; exact h₄.1,
      norm_pos_iff.mp (hb.symm ▸ h₃)⟩ hn
  refine ⟨f,hf,hf'.trans ?_,he⟩
  rw [heightScale,collisionScale,hb,tipAngularBound,tipVariationScale]
  have hu : (if collisionExponent k m < 1 then 1 else Real.log (1/r)) ≤
      1 + Real.log (1/r) := by split <;> linarith
  have hh : 0 ≤ tipRate k m * (r ^ collisionExponent k m / ‖P.eval ξ‖ ^ (1/(k:ℝ))) :=
    by positivity
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hu hh).trans (le_of_eq (by ring))

end HeunSpectralTrees.Geometry
