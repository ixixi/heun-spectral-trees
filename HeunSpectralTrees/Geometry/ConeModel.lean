module

public import HeunSpectralTrees.Geometry.ConeChart
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The initial arclength equation in the cone coordinate -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Set Filter
open scoped Topology

variable {k : ℕ} {s τ : ℝ} {u : ℝ → ℂ}

theorem model_ratio_pow (hk : 0 < k) {x v : ℂ}
    (h : (coneExponent k:ℂ)^k * x * v^k = 1) :
    x ≠ 0 ∧ v ≠ 0 ∧ (x/v)^k = (coneExponent k:ℂ)^k * x^(k+1) := by
  have hx := right_ne_zero_of_mul (left_ne_zero_of_mul (h.trans_ne one_ne_zero))
  have hv := right_ne_zero_of_mul (h.trans_ne one_ne_zero)
  refine ⟨hx,fun h => hv (by rw [h,zero_pow hk.ne']),?_⟩
  rw [div_pow,div_eq_iff hv,pow_succ']
  calc
    _ = (coneExponent k:ℂ)^k * x * v^k * x^k := by rw [h,one_mul]
    _ = _ := by ring

theorem model_deriv_algebra (hk : 0 < k) {x v q d : ℂ}
    (hq : q ≠ 0) (he : q^k = (coneExponent k:ℂ)^k*x^(k+1)) (hv : q*v = x)
    (hd : (k:ℂ)*q^(k-1)*d = (coneExponent k:ℂ)^k*(((k:ℂ)+1)*x^k*v)) :
    d = (coneExponent k:ℂ) := by
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  apply mul_left_cancel₀ (mul_ne_zero hk' (pow_ne_zero k hq))
  calc
    _ = q*((k:ℂ)*q^(k-1)*d) := by rw [← pow_sub_one_mul hk.ne' q]; ring
    _ = (coneExponent k:ℂ)^k * (((k:ℂ)+1)*x^k*(q*v)) := by rw [hd]; ring
    _ = _ := by rw [hv,he,pow_succ,← exponent_eq hk]; ring

theorem model_power (hk : 0 < k) (hτ : 0 < τ)
    (hu : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hd : ∀ s ∈ Ioo 0 τ, DifferentiableAt ℝ u s ∧ DifferentiableAt ℝ (deriv u) s)
    (h : ∀ s ∈ Ioo 0 τ, (coneExponent k:ℂ)^k * u s * deriv u s ^ k = 1)
    (hs : s ∈ Ioo 0 τ) : u s ^ (k+1) = (s:ℂ) ^ k := by
  let q := fun r => u r / deriv u r
  let c := (coneExponent k : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (coneExponent_pos k).ne'
  have hp (r : ℝ) (hr : r ∈ Ioo 0 τ) := model_ratio_pow hk (h r hr)
  have hq (r : ℝ) (hr : r ∈ Ioo 0 τ) : HasDerivAt q c r := by
    obtain ⟨hx,hv,he⟩ := hp r hr
    obtain ⟨h₁,h₂⟩ := hd r hr
    have h₃ : DifferentiableAt ℝ q r := h₁.div h₂ hv
    have ha := (h₃.hasDerivAt.fun_pow k).unique
      (((h₁.hasDerivAt.fun_pow (k+1)).const_mul (c^k)).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with w hw
        exact (hp w hw).2.2))
    rw [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] at ha
    have hdq := model_deriv_algebra hk (div_ne_zero hx hv) he (div_mul_cancel₀ _ hv) ha
    change deriv q r = c at hdq
    rw [← hdq]
    exact h₃.hasDerivAt
  have hlim : Tendsto q (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun r => q r ^ k) (𝓝[>] 0) (𝓝 0) := by
      have hh := (hu.pow (k+1)).const_mul (c^k)
      rw [zero_pow (Nat.succ_ne_zero _),mul_zero] at hh
      exact hh.congr' (Eventually.mono (Ioo_mem_nhdsGT hτ) fun _ hr => (hp _ hr).2.2.symm)
    have h₀ : 0 < 1/(k:ℝ) := by positivity
    have hn := hpow.norm.rpow_const (show ‖(0:ℂ)‖ ≠ 0 ∨ 0 ≤ 1/(k:ℝ) from Or.inr h₀.le)
    rw [norm_zero,Real.zero_rpow h₀.ne'] at hn
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine hn.congr' (Eventually.of_forall fun w => ?_)
    rw [norm_pow,← Real.rpow_natCast_mul (norm_nonneg _),
      mul_div_cancel₀ _ (by exact_mod_cast hk.ne' : (k:ℝ) ≠ 0),Real.rpow_one]
  let f := fun r : ℝ => q r - (r:ℂ)*c
  have hf (r) (hr : r ∈ Ioo 0 τ) : HasDerivAt f 0 r := by
    have hh : HasDerivAt (fun u : ℝ => (u:ℂ)*c) c r := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
        (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const c
    simpa only [sub_self] using (hq r hr).fun_sub hh
  have he : f s = 0 := by
    have ht : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      have hh := hlim.sub (((Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))).mul_const c)
      simpa only [Complex.ofReal_zero,zero_mul,sub_zero] using hh
    apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ht
    filter_upwards [Ioo_mem_nhdsGT hτ] with r hr
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun _ h => (hf _ h).differentiableAt.differentiableWithinAt)
      (fun _ h => (hf _ h).deriv) hs hr
  have hx : q s ^ k = c^k * u s ^ (k+1) := (hp s hs).2.2
  rw [sub_eq_zero.mp he,mul_pow,mul_comm] at hx
  exact mul_left_cancel₀ (pow_ne_zero k hc) hx.symm

end HeunSpectralTrees.Geometry
