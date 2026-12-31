module

public import HeunSpectralTrees.Selection.RankSpeed

/-!
# The derivative of the horizontal displacement along a ray
-/

@[expose] public section

open Polynomial Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k m : ℕ} {p v : Marked k} {γ : ℝ → ℂ} {s : ℝ}
    {U : Marked k × ℂ → ℂ} {a : ℂ}

theorem sampleShift_derivative (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hs : 0 < s)
    (hu : AnalyticAt ℂ U (p,γ s))
    (he : ∀ᶠ q in 𝓝 (p,γ s), a * U q ^ m * verticalPartial U q.1 q.2 ^ k =
      (q.2-q.1.2)/(rootPolynomial q.1.1).eval q.2) (v : Marked k) :
    HasDerivAt (fun r ↦ (k:ℂ) * sampleShift U p v γ r) (fieldVariation p v (γ s)) s := by
  have hd := natDegree_rootPolynomial p.1
  have hD := (mixed_partial hu v).2.hasDerivAt.comp s
    (hγ.differentiableAt hk hd hm hs).hasDerivAt
  obtain ⟨hS,hn,hlog⟩ := chart_speed_log hγ hk hm hs hu he
  have ha := left_ne_zero_of_mul (left_ne_zero_of_mul
    ((chart_speed_power hγ hk hm hs he.self_of_nhds).trans_ne one_ne_zero))
  obtain ⟨ht,hQ⟩ := hγ.regular hk hd hm hs
  rw [← chart_variation ha ht hQ hu he v,← chart_quotient_algebra
    (w := verticalPartial U p (γ s)) (r := deriv γ s) rfl hn hlog]
  exact (hD.fun_div hS.hasDerivAt hn).const_mul (k:ℂ)

theorem sampleShift_start (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hu : AnalyticAt ℂ U (p,p.2)) (h₀ : U (p,p.2) = 0)
    (he : ∀ᶠ q in 𝓝 (p,p.2), a * U q * verticalPartial U q.1 q.2 ^ k =
      (q.2-q.1.2)/(rootPolynomial q.1.1).eval q.2) (v : Marked k) :
    Tendsto (fun r ↦ (k:ℂ) * sampleShift U p v γ r) (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_const_nhds (x := p) |>.prodMk_nhds hγ.tendsto_start
  have hu' := (hu.continuousAt.tendsto.comp ht).const_mul a
  rw [h₀,mul_zero] at hu'
  have hi : Tendsto (fun r ↦ (chartSpeed U p γ r)⁻¹ ^ k) (𝓝[>] 0) (𝓝 0) := by
    refine hu'.congr' ?_
    filter_upwards [self_mem_nhdsWithin,ht.eventually he] with r hr he'
    have h := chart_speed_power hγ hk hm hr (a := a) (m := 1) (U := U)
      (by rw [pow_one]; exact he')
    rw [pow_one] at h
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left h
  have hk' : 0 < 1/(k:ℝ) := by positivity
  have hpow := hi.norm.rpow_const (show ‖(0:ℂ)‖ ≠ 0 ∨ 0 ≤ 1/(k:ℝ) from Or.inr hk'.le)
  rw [norm_zero,Real.zero_rpow hk'.ne'] at hpow
  have hv : Tendsto (fun r ↦ (chartSpeed U p γ r)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine hpow.congr' (Eventually.of_forall fun u ↦ ?_)
    rw [norm_pow,← Real.rpow_natCast_mul (norm_nonneg _),
      mul_div_cancel₀ _ (by exact_mod_cast hk.ne' : (k:ℝ) ≠ 0),Real.rpow_one]
  have hD : ContinuousAt (fun q ↦ fderiv ℂ U q (v,0)) (p,p.2) :=
    hu.fderiv.continuousAt.clm_apply continuousAt_const
  have h := ((hD.tendsto.comp ht).mul hv).const_mul (k:ℂ)
  rw [mul_zero,mul_zero] at h
  simpa only [sampleShift,parameterPartial,div_eq_mul_inv,Function.comp_def] using h

end HeunSpectralTrees.Selection
