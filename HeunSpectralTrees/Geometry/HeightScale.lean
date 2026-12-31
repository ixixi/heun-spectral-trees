module

public import HeunSpectralTrees.Geometry.LogDeviation
public import HeunSpectralTrees.Geometry.PowerDeviation
public import HeunSpectralTrees.Geometry.TrialLog
public import HeunSpectralTrees.Geometry.TrialComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common positive comparison scale for the two singularity types -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {θ ρ r s B a : ℝ} {V R : AnnularPair → ℂ} {A D C : ℂ → ℂ}
    {b L v : ℂ}


open Real

def heightScale (k m : ℕ) (P : Polynomial ℂ) (ξ b : ℂ) :=
  collisionScale k m P ξ b *
    (if collisionExponent k m < 1 then 1 else Real.log (1/‖b‖))

def heightFactor (k m : ℕ) : ℝ :=
  if collisionExponent k m < 1 then innerConstant k m else 1/(k:ℝ)

theorem root_exponent_le (k : ℕ) (hm' : 0 < m) : collisionExponent k m ≤ 1 := by
  unfold collisionExponent
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm'
  nlinarith [show 0 ≤ 1/(k:ℝ) by positivity]

theorem root_exponent_simple (k : ℕ) : collisionExponent k 1 = 1 := by
  rw [collisionExponent,Nat.cast_one,one_mul,add_sub_cancel_right]

theorem root_exponent_one_iff (hk : 0 < k) :
    collisionExponent k m = 1 ↔ m = 1 := by
  refine ⟨fun he => ?_,by rintro rfl; exact root_exponent_simple k⟩
  have hn : (1:ℝ)/k ≠ 0 := by positivity
  have hh : (m:ℝ) = 1 := by
    apply mul_right_cancel₀ hn
    unfold collisionExponent at he
    linarith
  exact_mod_cast hh

theorem scale_log_top (hb : Tendsto u l (𝓝[≠] 0)) :
    Tendsto (fun i => Real.log (1/‖u i‖)) l atTop := by
  have h := (tendsto_nhds_of_tendsto_nhdsWithin hb).norm
  rw [norm_zero] at h
  have h' : Tendsto (fun i => ‖u i‖) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,(hb.eventually self_mem_nhdsWithin).mono fun _ hi =>
      norm_pos_iff.mpr hi⟩
  simpa only [one_div] using! Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h')

theorem heightFactor_pos (hk : 0 < k) (hm : m < k) : 0 < heightFactor k m := by
  unfold heightFactor
  split
  · exact innerConstant_pos hk hm
  · positivity

theorem heightScale_pos (k m : ℕ) (hp : P.eval ξ ≠ 0) (hb : Tendsto u l (𝓝[≠] 0)) :
    ∀ᶠ i in l, 0 < heightScale k m P ξ (u i) := by
  filter_upwards [hb.eventually self_mem_nhdsWithin,(scale_log_top hb).eventually
    (eventually_gt_atTop (0:ℝ))] with i hi h
  exact mul_pos (collisionScale_pos k m hp hi) (by split <;> first | exact h | exact zero_lt_one)

theorem heightScale_dominates (k : ℕ) (hm' : 0 < m)
    (hp : P.eval ξ ≠ 0) (hb : Tendsto u l (𝓝[≠] 0)) :
    Tendsto (fun i => u i / (heightScale k m P ξ (u i):ℂ)) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  let K := ‖P.eval ξ‖ ^ (1/(k:ℝ))
  have hK : 0 < K := Real.rpow_pos_of_pos (norm_pos_iff.mpr hp) _
  rcases (root_exponent_le k hm').lt_or_eq with ha|ha
  · have hh := (tendsto_nhds_of_tendsto_nhdsWithin hb).norm
    rw [norm_zero] at hh
    have h₁ := (hh.rpow_const (Or.inr (sub_pos.mpr ha).le)).mul_const K
    rw [Real.zero_rpow (sub_pos.mpr ha).ne',zero_mul] at h₁
    apply h₁.congr'
    filter_upwards [hb.eventually self_mem_nhdsWithin,heightScale_pos k m hp hb] with i hi hs
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,heightScale,ite_eq_left ha,mul_one,
      collisionScale,Real.rpow_sub (norm_pos_iff.mpr hi),Real.rpow_one]
    rw [div_div_eq_mul_div,mul_div_right_comm]
  · have h₁ := (scale_log_top hb).inv_tendsto_atTop.const_mul K
    rw [mul_zero] at h₁
    apply h₁.congr'
    filter_upwards [hb.eventually self_mem_nhdsWithin,heightScale_pos k m hp hb] with i hi hs
    have hn := norm_ne_zero_iff.mpr hi
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,heightScale,ite_eq_right (not_lt.mpr ha.ge),
      collisionScale,ha,Real.rpow_one]
    rw [div_mul_eq_div_div,div_div_cancel₀ hn,div_eq_mul_inv]
    rfl

end HeunSpectralTrees.Geometry
