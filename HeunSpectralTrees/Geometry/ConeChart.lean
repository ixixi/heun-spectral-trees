module

public import HeunSpectralTrees.Geometry.MeanChart
public import HeunSpectralTrees.Geometry.InitialScale
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Removing the initial fractional power by a joint analytic coordinate -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {k : ℕ} {p : E} {F : E × ℂ → ℂ}

theorem exponent_eq (hk : 0 < k) :
    (coneExponent k:ℂ) * k = (k:ℂ)+1 := by
  have h : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [coneExponent,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_div,
    Complex.ofReal_natCast,add_mul,one_mul,div_mul_cancel₀ _ h]

theorem mean_log_derivative (hk : 0 < k) {R H v d : ℂ} (hr : R ≠ 0)
    (he : R^(k+1) = H^k)
    (hd : ((k:ℂ)+1)*R^k*v = (k:ℂ)*H^(k-1)*d) :
    (coneExponent k:ℂ) * H * v = R*d := by
  have h₁ : ((k:ℂ)+1) * H * v = (k:ℂ)*R*d := by
    apply mul_left_cancel₀ (pow_ne_zero k hr)
    rw [pow_succ] at he
    linear_combination H * hd + (k:ℂ) * d * (pow_sub_one_mul hk.ne' H)
      - (k:ℂ) * d * he
  apply mul_left_cancel₀ (by exact_mod_cast hk.ne' : (k:ℂ) ≠ 0)
  rw [← mul_assoc,← mul_assoc,mul_comm (k:ℂ) (coneExponent k:ℂ),exponent_eq hk,h₁,mul_assoc]

theorem mean_cone_algebra (hk : 0 < k) {R H v d z f : ℂ} (hr : R ≠ 0) (hh : H ≠ 0)
    (he : R^(k+1) = H^k)
    (hd : ((k:ℂ)+1)*R^k*v = (k:ℂ)*H^(k-1)*d)
    (hf : (coneExponent k:ℂ)*H + z*d = f) :
    (coneExponent k:ℂ)^k * (z*R) * (R+z*v)^k = z * f^k := by
  have h : (coneExponent k:ℂ) * H * (R+z*v) = R*f := by
    linear_combination z * (mean_log_derivative hk hr he hd) + R * hf
  apply mul_left_cancel₀ (pow_ne_zero k hh)
  calc
    _ = z*R * ((coneExponent k:ℂ)*H*(R+z*v))^k := by simp only [mul_pow]; ring
    _ = z * R^(k+1) * f^k := by rw [h,mul_pow,pow_succ]; ring
    _ = _ := by rw [he]; ring

theorem cone_factor (hk : 0 < k) (hF : AnalyticAt ℂ F (p,0)) (hn : F (p,0) ≠ 0) :
    ∃ R : E × ℂ → ℂ, AnalyticAt ℂ R (p,0) ∧ R (p,0) ≠ 0 ∧
      ∀ᶠ q in 𝓝 (p,(0:ℂ)), (coneExponent k:ℂ)^k * (q.2*R q) *
        deriv (fun z => z*R (q.1,z)) q.2 ^ k = q.2 * F q ^ k := by
  obtain ⟨H,hH,h⟩ := powerMean_chart hF (b := 1/(k:ℝ)) (by positivity)
  have h₀ : H (p,0) ≠ 0 := by
    intro he
    have hh := h.self_of_nhds
    simp [he] at hh
    exact hn hh.symm
  obtain ⟨R,hR,hpow⟩ := analytic_root (Nat.succ_pos k) (hH.pow k) (pow_ne_zero _ h₀)
  have he : R (p,0) ≠ 0 := by
    intro he
    have hh : R (p,0) ^ (k+1) = H (p,0) ^ k := hpow.self_of_nhds
    rw [he,zero_pow (Nat.succ_ne_zero _)] at hh
    exact pow_ne_zero k h₀ hh.symm
  refine ⟨R,hR,he,?_⟩
  filter_upwards [h,eventually_eventually_nhds.mpr hpow,hR.eventually_analyticAt,
    hH.eventually_analyticAt,hR.continuousAt.eventually_ne he,
    hH.continuousAt.eventually_ne h₀] with q hq hpow' hR' hH' hne hn'
  have h₁ := (analytic_at_slice hR').differentiableAt.hasDerivAt
  have h₂ := (analytic_at_slice hH').differentiableAt.hasDerivAt
  have ht : Tendsto (fun z => (q.1,z)) (𝓝 q.2) (𝓝 q) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hd := (h₁.fun_pow (k+1)).unique
    ((h₂.fun_pow k).congr_of_eventuallyEq (ht.eventually hpow'))
  rw [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] at hd
  have hd' := ((hasDerivAt_id' q.2).fun_mul h₁).deriv
  rw [one_mul] at hd'
  rw [hd']
  apply mean_cone_algebra hk hne hn' hpow'.self_of_nhds hd
  simpa only [coneExponent,Complex.ofReal_add,Complex.ofReal_one,add_comm (1:ℂ)] using hq

end HeunSpectralTrees.Geometry
