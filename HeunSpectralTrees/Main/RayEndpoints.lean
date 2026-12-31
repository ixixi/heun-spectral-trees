module

public import HeunSpectralTrees.Main.RayDivided
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Vanishing boundary terms on shortest rays -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Polynomial Filter Topology MeasureTheory Set

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {γ : ℝ → ℂ} {ξ : Fin (k+1) → ℂ}

theorem reciprocal_start (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) :
    Tendsto (fun s => (deriv γ s)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have ht := hγ.tendsto_start
  have h := (ht.sub_const t).div (Q.continuous.continuousAt.tendsto.comp ht) hq
  rw [sub_self,zero_div] at h
  have h₁ : Tendsto (fun s => (deriv γ s)⁻¹ ^ k) (𝓝[>] 0) (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Pi.div_apply,Function.comp_apply,← hγ.arclength hk hd hQ hm hs,inv_pow]
    have hn := sub_ne_zero.mpr (hγ.regular hk hd hm hs).1
    rw [div_eq_mul_inv,mul_inv,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  have hk' : 0 < 1/(k:ℝ) := by positivity
  have h₂ := h₁.norm.rpow_const (show ‖(0:ℂ)‖ ≠ 0 ∨ 0 ≤ 1/(k:ℝ) from Or.inr hk'.le)
  rw [norm_zero,Real.zero_rpow hk'.ne'] at h₂
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine h₂.congr' (Eventually.of_forall fun u => ?_)
  rw [norm_pow,← Real.rpow_natCast_mul (norm_nonneg _),
    mul_div_cancel₀ _ (by exact_mod_cast hk.ne' : (k:ℝ) ≠ 0),Real.rpow_one]

theorem reciprocal_end (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    Tendsto (fun s => (deriv γ s)⁻¹) atTop (𝓝 0) := by
  obtain ⟨hb,_,hv⟩ := hγ.terminal_limit hk hd hQ hm
  have h := (hv.inv₀ hb).mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero)
  rw [Complex.ofReal_zero,mul_zero] at h
  refine h.congr fun s => ?_
  have hn := Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne'
  simp only [Function.comp_def,Real.exp_neg,Complex.ofReal_inv,mul_inv,inv_inv,div_eq_mul_inv]
  rw [mul_assoc,mul_inv_cancel₀ hn,mul_one]

theorem ray_ftc_limit {b : ℂ} {f g : ℝ → ℂ} (h : ∀ s : ℝ, 0 < s → HasDerivAt f (g s) s)
    (h₀ : Tendsto f (𝓝[>] 0) (𝓝 0)) (hend : Tendsto f atTop (𝓝 b))
    (hi : IntegrableOn g (Ioi (0:ℝ))) : (∫ s in Ioi (0:ℝ), g s) = b := by
  let F := fun s => if s = 0 then 0 else f s
  have eq : EqOn F f (Ioi (0:ℝ)) := fun s hs => ite_eq_right (ne_of_gt hs)
  have c : ContinuousWithinAt F (Ici 0) 0 := by
    rw [show Ici (0:ℝ) = insert 0 (Ioi 0) by ext x; simp [le_iff_eq_or_lt,eq_comm],
      continuousWithinAt_insert_self,ContinuousWithinAt,show F 0 = 0 by simp [F]]
    exact h₀.congr' (Eventually.mono self_mem_nhdsWithin fun s hs => (eq hs).symm)
  have d : ∀ s ∈ Ioi (0:ℝ), HasDerivAt F (g s) s := fun s hs =>
    (h s hs).congr_of_eventuallyEq ((lt_mem_nhds hs).mono fun _ hx => eq hx)
  have e : Tendsto F atTop (𝓝 b) := hend.congr'
    ((eventually_gt_atTop 0).mono fun s hs => (eq hs).symm)
  simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto c d hi e

theorem ray_ftc {f g : ℝ → ℂ} (h : ∀ s : ℝ, 0 < s → HasDerivAt f (g s) s)
    (h₀ : Tendsto f (𝓝[>] 0) (𝓝 0)) (hend : Tendsto f atTop (𝓝 0))
    (hi : IntegrableOn g (Ioi (0:ℝ))) : (∫ s in Ioi (0:ℝ), g s) = 0 :=
  ray_ftc_limit h h₀ hend hi

end HeunSpectralTrees.Energy
