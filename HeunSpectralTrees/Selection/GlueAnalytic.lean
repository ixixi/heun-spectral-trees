module

public import HeunSpectralTrees.Selection.GlueDescent
import Mathlib.Tactic.Ring

/-!
# Holomorphic descent and the Euler equation in the original plane
-/

@[expose] public noncomputable section

open Filter Topology Set Metric

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {U : Set ℂ} {a z : ℂ} {B P G : ℂ → ℂ}

theorem tipLift_derivative (k : ℕ) (a u : ℂ) :
    HasDerivAt (tipLift k a) ((k:ℂ)*u^(k-1)) u :=
  (hasDerivAt_pow k u).const_add a

theorem TipDevelopment.quotient_analytic (h : TipDevelopment k a B P U)
    (hk : 2 ≤ k) (hu : IsOpen U) (hc : IsPreconnected U)
    (ha : a ∈ U) (hb : AnalyticAt ℂ B a) :
    AnalyticOnNhd ℂ (tipQuotient k a B P) U := by
  intro z hz
  by_cases he : z = a
  · rw [he]
    exact (h.quotient_at_tip hk hu ha hb).1
  let u := tipPreimage k a z
  have hk' : 0 < k := by omega
  have he' : tipLift k a u = z := tipPreimage_right hk' a z
  have hn : u ≠ 0 := by
    intro h
    apply he
    rw [← he',tipLift,h,zero_pow hk'.ne',add_zero]
  let L := tipLift k a
  have hl := tipLift_analytic k a u
  have hd : deriv L u ≠ 0 := by
    rw [show deriv L u = _ from (tipLift_derivative k a u).deriv]
    exact mul_ne_zero (by exact_mod_cast hk'.ne') (pow_ne_zero _ hn)
  let V := hl.hasStrictDerivAt.localInverse L _ u hd
  have hv : AnalyticAt ℂ V z := by rw [← he']; exact hl.analyticAt_localInverse hd
  have hv' : ∀ᶠ w in 𝓝 z, L (V w) = w := by
    rw [← he']
    exact hl.hasStrictDerivAt.eventually_right_inverse hd
  have h₀ : V z = u := by rw [← he']; exact (hl.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  have hh : AnalyticAt ℂ P (V z) := by
    rw [h₀]
    exact h.analytic hu u (show tipLift k a u ∈ U by rwa [he'])
  have hn' : V z ≠ 0 := h₀.trans_ne hn
  apply ((hh.comp hv).div (hv.pow (k-1)) (pow_ne_zero _ hn')).congr
  filter_upwards [hv',hu.mem_nhds hz,hv.continuousAt.eventually_ne hn'] with w hw hw' hw''
  have hl' : tipLift k a (V w) = w := hw
  have hp := h.quotient_pullback hk hu hc ha (u := V w) (by rwa [hl'])
  rw [hl'] at hp
  simp [hp.symm,pow_ne_zero _ hw'']

theorem TipDevelopment.quotient_euler (h : TipDevelopment k a B P U)
    (hk : 2 ≤ k) (hu : IsOpen U) (hc : IsPreconnected U)
    (ha : a ∈ U) (hb : AnalyticAt ℂ B a) (hz : z ∈ U) :
    let G := tipQuotient k a B P
    ((k-1:ℕ):ℂ)*G z + (k:ℂ)*(z-a)*deriv G z = (k:ℂ)*B z := by
  let G := tipQuotient k a B P
  by_cases he : z = a
  · simpa only [he,sub_self,mul_zero,zero_mul,add_zero] using (h.quotient_at_tip hk hu ha hb).2
  let u := tipPreimage k a z
  have hk' : 0 < k := by omega
  have he' : tipLift k a u = z := tipPreimage_right hk' a z
  have hm : tipLift k a u ∈ U := by rwa [he']
  have hn : u ≠ 0 := by
    intro h
    apply he
    rw [← he',tipLift,h,zero_pow hk'.ne',add_zero]
  have hd := (h.quotient_analytic hk hu hc ha hb _ hm).differentiableAt.hasDerivAt
  have hd' := (hasDerivAt_pow (k-1) u).mul (hd.comp u (tipLift_derivative k a u))
  have heq : P =ᶠ[𝓝 u] (fun v ↦ v^(k-1)*G (tipLift k a v)) := by
    filter_upwards [(tipLift_continuous k a).continuousAt.eventually (hu.mem_nhds hm)] with v hv
    exact (h.quotient_pullback hk hu hc ha hv).symm
  have hd₀ := (hd'.congr_of_eventuallyEq heq).unique (h.2 u hm)
  have hp : u^(k-1)*u^(k-1) = u^(k-2)*u^k := by
    rw [← pow_add,← pow_add,show k-1+(k-1)=k-2+k by omega]
  rw [← he']
  apply mul_left_cancel₀ (pow_ne_zero (k-2) hn)
  change _ * (((k-1:ℕ):ℂ)*G _ + _ * deriv G _) = _
  rw [show tipLift k a u - a = u^k from add_sub_cancel_left _ _]
  calc
    _ = ((k-1:ℕ):ℂ)*u^(k-2)*G (tipLift k a u) +
        (u^(k-2)*u^k)*((k:ℂ)*deriv G (tipLift k a u)) := by ring
    _ = tipDifferential k a B u := by
      rw [← hp,← hd₀]
      simp only [G,Function.comp_apply,show k-1-1 = k-2 by omega]
      ring
    _ = _ := by unfold tipDifferential; ring

end HeunSpectralTrees.Selection
