module

public import HeunSpectralTrees.Finite.HighDeveloping
public import HeunSpectralTrees.Geometry.Branch
public import HeunSpectralTrees.Geometry.Terminal

@[expose] public section

/-! # Normalization of a ray by the common sector time -/

namespace HeunSpectralTrees.Finite.High

open Geometry Set Filter Topology Real Polynomial

noncomputable section

variable {k : ℕ} {a v : ℂ} {γ : ℝ → ℂ} {Q : Polynomial ℂ}

theorem departure_normalization (x : Sectors k) :
    Tendsto (fun t => (↑(exp t):ℂ)/↑(departureScale k (x.clock.s t))) atBot (𝓝 1) := by
  have h := x.clock_bot.rexp
  rw [exp_zero] at h
  have he := Complex.continuous_ofReal.continuousAt.tendsto.comp h
  rw [Complex.ofReal_one] at he
  apply he.congr'
  filter_upwards with t
  have hp := x.clock.hs t
  change (↑(exp (t - log (x.clock.s t)/P k)) : ℂ) = _
  rw [departureScale,rpow_def_of_pos hp,exp_sub,Complex.ofReal_div,P,div_div_eq_mul_div,
    mul_div_assoc]

theorem ray_departure_limit (x : Sectors k) (ha : a ≠ 0)
    (hf : Tendsto (fun s => (γ s-v)/(departureScale k s:ℂ)) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => (↑(exp t):ℂ)*a*(1/(γ (x.clock.s t)-v))) atBot (𝓝 1) := by
  have hs := tendsto_nhdsWithin_iff.mpr ⟨x.clock.sBot,
    (Eventually.of_forall x.clock.hs : ∀ᶠ u : ℝ in atBot, x.clock.s u ∈ Ioi 0)⟩
  have h := ((departure_normalization x).mul_const a).div (hf.comp hs) ha
  rw [one_mul,div_self ha] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  have hn := Complex.ofReal_ne_zero.mpr (departureScale_pos k (x.clock.hs t)).ne'
  rw [Pi.div_apply,Function.comp_apply,div_mul_eq_mul_div,div_div_div_cancel_right₀ hn,← mul_one_div]

theorem ray_terminal_limit (x : Sectors k) (hc : x.cylinder = 1) (ha : a ≠ 0)
    (hγ : IsShortestRay k Q v γ) (hd : Q.natDegree = k+1)
    (hq : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k) :
    ∃ c ≠ 0, Tendsto (fun t => (↑(exp t):ℂ)*a*(1/(γ (x.s t)-v))) atTop (𝓝 c) := by
  obtain ⟨hn,hg,_⟩ := hγ.terminal_limit x.hk0 hd hq hm
  have hv : Tendsto (fun t => v/(exp (x.s t):ℂ)) atTop (𝓝 0) := by
    have he := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_exp_neg_atTop_nhds_zero.comp x.sTop)
    rw [Complex.ofReal_zero] at he
    simpa only [Function.comp_def,exp_neg,Complex.ofReal_inv,mul_zero,div_eq_mul_inv]
      using he.const_mul v
  have hu := (hg.comp x.sTop).sub hv
  rw [sub_zero] at hu
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp x.lag_top.rexp
  have hn' := Complex.ofReal_ne_zero.mpr (exp_pos x.outerShift).ne'
  refine ⟨_,div_ne_zero (mul_ne_zero hn' ha) hn,((ht.mul_const a).div hu hn).congr' ?_⟩
  filter_upwards with t
  have h : (↑(exp (x.s t)):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  simp only [Pi.div_apply,Function.comp_apply,Sectors.lag,hc,div_one,exp_sub,Complex.ofReal_div]
  rw [← sub_div,div_mul_eq_mul_div,div_div_div_cancel_right₀ h,mul_one_div]

end
end HeunSpectralTrees.Finite.High
