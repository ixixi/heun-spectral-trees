module

public import HeunSpectralTrees.Geometry.Labelled
public import HeunSpectralTrees.Geometry.Branch
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Slope bounds up to the moving mark -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set
open scoped Topology

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {Q : Polynomial ℂ} {a : ℂ} {γ : ℝ → ℂ} {s b : ℝ}

theorem continuous_eval_labels (k : ℕ) :
    Continuous (fun p : (Fin (k+1) → ℂ) × ℂ => (rootPolynomial p.1).eval p.2) := by
  simp_rw [eval_rootPolynomial]
  fun_prop

theorem deriv_eval_labels (ξ : Fin (k+1) → ℂ) (a : ℂ) :
    deriv (fun z => (rootPolynomial ξ).eval z) a =
      ∑ i, ∏ j ∈ Finset.univ.erase i, (a-ξ j) := by
  simp_rw [eval_rootPolynomial]
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i z => z-ξ i) (f' := fun _ => 1)
    (fun i _ => (hasDerivAt_id' a).sub_const (ξ i))
  simpa only [smul_eq_mul,mul_one] using h.deriv

theorem continuous_deriv_labels (k : ℕ) :
    Continuous (fun p : (Fin (k+1) → ℂ) × ℂ =>
      deriv (fun z => (rootPolynomial p.1).eval z) p.2) := by
  simp_rw [deriv_eval_labels]
  fun_prop

def departureSlope (k : ℕ) (Q : Polynomial ℂ) (a z : ℂ) : ℂ :=
  1 + (1 - (z-a)*deriv (fun w => Q.eval w) z / Q.eval z) / (k:ℂ)

theorem departureSlope_self (k : ℕ) (Q : Polynomial ℂ) (a : ℂ) :
    departureSlope k Q a a = (coneExponent k : ℂ) := by
  simp [departureSlope,coneExponent]

theorem departureSlope_continuousAt (hq : (rootPolynomial ξ).eval a ≠ 0) :
    ContinuousAt (fun p : ((Fin (k+1) → ℂ) × ℂ) × ℂ =>
      departureSlope k (rootPolynomial p.1.1) p.1.2 p.2) ((ξ,a),a) := by
  let f := fun p : ((Fin (k+1) → ℂ) × ℂ) × ℂ => (p.1.1,p.2)
  have hf : Continuous f := by unfold f; fun_prop
  have hd := (continuous_deriv_labels k).comp hf
  have he := (continuous_eval_labels k).comp hf
  exact continuousAt_const.add ((continuousAt_const.sub
    (((continuous_snd.sub (continuous_snd.comp continuous_fst)).continuousAt.mul
      hd.continuousAt).div (he.continuousAt (x := ((ξ,a),a))) hq)).div_const _)

theorem IsShortestRay.ratio_deriv_closed (hγ : IsShortestRay k Q a γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval a ≠ 0)
    (hs : 0 ≤ s) :
    HasDerivWithinAt (departureRatio a γ) (departureSlope k Q a (γ s)) (Ici s) s := by
  rcases hs.eq_or_lt with h|h
  · subst s
    rw [hγ.1 0 le_rfl,departureSlope_self]
    apply HasDerivWithinAt.Ici_of_Ioi
    apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mpr
    apply (hγ.ratio_limit hk hd hQ hm hq).congr'
    filter_upwards with u
    rw [slope,sub_zero,show departureRatio a γ 0 = 0 by simp [departureRatio,hγ.1 0 le_rfl],
      vsub_eq_sub,sub_zero,Complex.real_smul,Complex.ofReal_inv,mul_comm]
    exact div_eq_mul_inv _ _
  · exact (hγ.ratio_deriv hk hd hQ hm h).hasDerivWithinAt

theorem IsShortestRay.ratio_bound (hγ : IsShortestRay k Q a γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval a ≠ 0) (hs : 0 < s)
    (h : ∀ r ∈ Ico 0 s, ‖departureSlope k Q a (γ r) - (coneExponent k:ℂ)‖ ≤ b) :
    ‖departureRatio a γ s / (s:ℂ) - (coneExponent k:ℂ)‖ ≤ b := by
  let c := (coneExponent k:ℂ)
  let f := fun r : ℝ => departureRatio a γ r - (r:ℂ)*c
  let A := fun r => departureSlope k Q a (γ r) - c
  have hf (r : ℝ) (hr : 0 ≤ r) : HasDerivWithinAt f (A r) (Ici r) r := by
    have h₁ : HasDerivAt (fun u : ℝ => (u:ℂ)*c) c r := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const c
    exact (hγ.ratio_deriv_closed hk hd hQ hm hq hr).sub h₁.hasDerivWithinAt
  have hc : ContinuousOn f (Icc 0 s) := by
    intro r hr
    rcases hr.1.eq_or_lt with h|h
    · subst r
      exact (hf 0 le_rfl).continuousWithinAt.mono Icc_subset_Ici_self
    · have h₁ := (hγ.ratio_deriv hk hd hQ hm h).continuousAt
      exact (h₁.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).continuousWithinAt
  have hl := norm_image_sub_le_of_norm_deriv_right_le_segment hc
    (fun r hr => hf r hr.1) h s (right_mem_Icc.mpr hs.le)
  have h₀ : f 0 = 0 := by simp [f,departureRatio,hγ.1 0 le_rfl]
  rw [h₀,sub_zero,sub_zero] at hl
  have he : departureRatio a γ s / (s:ℂ) - c = f s / (s:ℂ) := by
    unfold f
    rw [sub_div,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
  change ‖departureRatio a γ s / (s:ℂ) - c‖ ≤ b
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  exact (div_le_iff₀ hs).mpr hl

end HeunSpectralTrees.Geometry
