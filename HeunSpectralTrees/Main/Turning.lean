module

public import HeunSpectralTrees.Geometry.Ratio
public import HeunSpectralTrees.Setup.Operator
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The inverse logarithmic velocity in a large annulus -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Filter Topology Bornology Polynomial Set Geometry
variable {k : ℕ} (A : Operator k) {γ : ℝ → ℂ} {s : ℝ} {t z : ℂ}

theorem ratio_at_infinity :
    Tendsto (fun z : ℂ => z * (A.Q k).derivative.eval z / (A.Q k).eval z)
      (cobounded ℂ) (𝓝 ((k:ℂ)+1)) := by
  let Q := A.Q k
  have hd : Q.natDegree = k+1 := A.degree_top
  have h₁ : Q.reverse.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero,coeff_zero_reverse,A.monic.leadingCoeff]
  have h₂ : Q.derivative.reverse.eval 0 = (k:ℂ)+1 := by
    rw [← coeff_zero_eq_eval_zero,coeff_zero_reverse,leadingCoeff_derivative,
      hd,A.monic.leadingCoeff,one_mul,Nat.cast_succ]
  have ht := (Q.derivative.reverse.continuous.continuousAt.tendsto (x:=0)).div
    (Q.reverse.continuous.continuousAt.tendsto (x:=0)) (by rw [h₁]; exact one_ne_zero)
  rw [h₂,h₁,div_one] at ht
  refine (ht.comp (tendsto_inv₀_cobounded (α:=ℂ))).congr' ?_
  filter_upwards [eventually_ne_cobounded 0] with z hz
  let _ : Invertible z := invertibleOfNonzero hz
  have h := eval₂_reverse_mul_pow (RingHom.id ℂ) z Q
  have h' := eval₂_reverse_mul_pow (RingHom.id ℂ) z Q.derivative
  rw [eval₂_id,eval₂_id,invOf_eq_inv,hd,pow_succ] at h
  rw [eval₂_id,eval₂_id,invOf_eq_inv,natDegree_derivative,hd,Nat.add_sub_cancel] at h'
  change _ = z*Q.derivative.eval z / Q.eval z
  rw [← h,← h']
  simp only [Function.comp_apply,Pi.div_apply]
  rw [mul_comm z, ← mul_assoc, mul_div_mul_right _ _ hz, mul_div_mul_right _ _
    (pow_ne_zero _ hz)]

theorem ratio_near_degree :
    ∀ᶠ z in cobounded ℂ, (k:ℝ) + 1/2 <
      (z * (A.Q k).derivative.eval z / (A.Q k).eval z).re := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp A.ratio_at_infinity
  apply h.eventually
  apply lt_mem_nhds
  simp only [Complex.add_re,Complex.natCast_re,Complex.one_re]
  linarith

theorem inside_real_part (hz : ‖z‖ < ‖t‖) : (z/(z-t)).re < 1/2 := by
  have hn : z-t ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne norm hz.ne)
  have hp := Complex.normSq_pos.mpr hn
  have ht := pow_lt_pow_left₀ hz (norm_nonneg z) (by decide : (2:ℕ) ≠ 0)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.normSq_apply] at ht
  rw [Complex.div_re,← add_div,div_lt_iff₀ hp,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im]
  linarith

def radialVelocity (γ : ℝ → ℂ) (s : ℝ) : ℝ := (γ s / deriv γ s).re

theorem radialVelocity_derivative (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    (hγ : IsShortestRay k (A.Q k) t γ) (hs : 0 < s) :
    HasDerivAt (radialVelocity γ)
      (1 + ((γ s/(γ s-t)).re -
        (γ s * (A.Q k).derivative.eval (γ s) / (A.Q k).eval (γ s)).re) / (k:ℝ)) s := by
  have hp := A.pos
  have hg (r : ℝ) (hr : 0 < r) := sub_ne_zero.mpr
    (hγ.regular hp A.degree_top hm hr).1
  have hq := (hγ.regular hp A.degree_top hm hs).2
  have hv := hγ.velocity_ne_zero hp A.degree_top A.monic hm hs
  have h := (hγ.differentiableAt hp A.degree_top hm hs).hasDerivAt
  have hd := (h.fun_div (h.sub_const t) (hg s hs)).mul
    (hγ.ratio_deriv hp A.degree_top A.monic hm hs)
  have hh : HasDerivAt (fun u => γ u / deriv γ u)
      (1 + (γ s/(γ s-t) - γ s * (A.Q k).derivative.eval (γ s) / (A.Q k).eval (γ s)) /
        (k:ℂ)) s := by
    have hn := hg s hs
    have hk : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    refine HasDerivAt.congr_of_eventuallyEq (f:=
      fun u => (γ u / (γ u-t)) * departureRatio t γ u) ?_ ?_
    · convert hd using 1
      rw [Polynomial.deriv,departureRatio]
      field_simp
      ring
    · filter_upwards [lt_mem_nhds hs] with u hu
      dsimp only [departureRatio]
      rw [← mul_div_assoc, div_mul_cancel₀ _ (hg u hu)]
  have hr : HasDerivAt (radialVelocity γ) _ s := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hh
  simp only [Complex.reCLM_apply,Complex.add_re,Complex.one_re,
    ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.sub_re] at hr
  exact hr


theorem radialVelocity_negative (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    (hγ : IsShortestRay k (A.Q k) t γ) (hs : 0 < s) (hz : ‖γ s‖ < ‖t‖)
    (hQ : (k:ℝ) + 1/2 < (γ s * (A.Q k).derivative.eval (γ s) / (A.Q k).eval (γ s)).re) :
    deriv (radialVelocity γ) s < 0 := by
  rw [(A.radialVelocity_derivative hm hγ hs).deriv, add_comm, ← lt_sub_iff_add_lt,
    div_lt_iff₀ (Nat.cast_pos.mpr A.pos : (0:ℝ) < k)]
  linarith [inside_real_part hz]

theorem norm_derivative (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    (hγ : IsShortestRay k (A.Q k) t γ) (hs : 0 < s) :
    HasDerivAt (fun x => ‖γ x‖^2) (2 * ‖deriv γ s‖^2 * radialVelocity γ s) s := by
  have hv := hγ.velocity_ne_zero A.pos A.degree_top A.monic hm hs
  have hp := (Complex.normSq_pos.mpr hv).ne'
  have he := (hγ.differentiableAt A.pos A.degree_top hm hs).hasDerivAt.norm_sq
  convert he using 1
  change _ = 2 * (deriv γ s * star (γ s)).re
  rw [radialVelocity, ← Complex.normSq_eq_norm_sq, Complex.div_re,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

end HeunSpectralTrees.Operator
