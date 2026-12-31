module

public import HeunSpectralTrees.Selection.RankEndChart

/-!
# First variation from the last sample to infinity
-/

@[expose] public section

open Polynomial Filter Topology Set MeasureTheory
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {P : Marked k × ℂ → ℂ}

theorem end_shift_derivative (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hp : ∀ᶠ q in 𝓝 (p,(0:ℂ)), AnalyticAt ℂ P q ∧
      HasDerivAt (fun w ↦ P (q.1,w))
        (dslope (endFactor k (rootPolynomial q.1.1) q.1.2) 0 q.2) q.2) :
    ∀ᶠ s in atTop, ∀ v : Marked k, HasDerivAt
      (fun r ↦ (k:ℂ) * -parameterPartial P p v (γ r)⁻¹) (fieldVariation p v (γ s)) s := by
  have hd := natDegree_rootPolynomial p.1
  have hQ := monic_rootPolynomial p.1
  have h := tendsto_const_nhds (x := p) |>.prodMk_nhds (hγ.inverse_limit hk hd hQ hm)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hγ.end_velocity hk hd hQ hm)
  filter_upwards [h.eventually (eventually_eventually_nhds.mpr hp),
    ((hγ.escape hk hd hQ hm).eventually (eventually_gt_atTop 0)).mono (fun _ h ↦ norm_pos_iff.mp h),eventually_gt_atTop 0,eventually_gt_atTop R] with s hs hn hs' hr v
  let U := rankEndChart P (γ s)
  have he := rank_end_window hn hs
  have hu : ∀ᶠ q in 𝓝 (p,γ s), 1 * U q ^ 0 * verticalPartial U q.1 q.2 ^ k =
      (q.2-q.1.2)/(rootPolynomial q.1.1).eval q.2 := by
    filter_upwards [he] with q hq
    unfold U
    rw [pow_zero,one_mul,one_mul,hq.2.2.1,endDifferential_pow hk (natDegree_rootPolynomial _) _ hq.1]
  refine (sampleShift_derivative hγ hk hm hs' he.self_of_nhds.2.1 hu v).congr_of_eventuallyEq ?_
  have ht := (continuous_const (y := p) |>.prodMk hγ.2.1).tendsto s
  filter_upwards [ht.eventually he,lt_mem_nhds hr] with r hh hr'
  change R < r at hr'
  rw [sampleShift,chartSpeed,hh.2.2.1,(hR r hr'.le).2,div_one,hh.2.2.2 v]

theorem end_shift_limit (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (h₀ : ∀ q, P (q,0) = 0) (hp : AnalyticAt ℂ P (p,0)) (v : Marked k) :
    Tendsto (fun r ↦ (k:ℂ) * -parameterPartial P p v (γ r)⁻¹) atTop (𝓝 0) := by
  have hd := natDegree_rootPolynomial p.1
  have hQ := monic_rootPolynomial p.1
  have h := tendsto_const_nhds (x := p) |>.prodMk_nhds (hγ.inverse_limit hk hd hQ hm)
  have ha : ContinuousAt (fun q ↦ fderiv ℂ P q (v,0)) (p,0) :=
    hp.fderiv.continuousAt.clm_apply continuousAt_const
  have hc : parameterPartial P p v 0 = 0 :=
    (parameter_partial hp v).unique ((hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ h₀ _))
  have hh := (ha.tendsto.comp h).neg.const_mul (k:ℂ)
  unfold parameterPartial at hc
  rw [hc,neg_zero,mul_zero] at hh
  exact hh

theorem end_shift_integral (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (ht : (rootPolynomial p.1).eval p.2 ≠ 0) (h₀ : ∀ q, P (q,0) = 0)
    (hp : ∀ᶠ q in 𝓝 (p,(0:ℂ)), AnalyticAt ℂ P q ∧
      HasDerivAt (fun w ↦ P (q.1,w))
        (dslope (endFactor k (rootPolynomial q.1.1) q.1.2) 0 q.2) q.2) :
    ∀ᶠ s in atTop, ∀ v : Marked k, (∫ r in Ioi s, fieldVariation p v (γ r)) =
      (k:ℂ) * parameterPartial P p v (γ s)⁻¹ := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (end_shift_derivative hγ hk hm hp)
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop 0] with s hs hs' v
  have he := end_shift_limit hγ hk hm h₀ hp.self_of_nhds.1 v
  have hi := (variation_integral hγ hk hm ht v).1.mono_set (Ioi_subset_Ioi hs')
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (hR s hs v).continuousAt.continuousWithinAt
    (fun r hr ↦ hR r (hs.trans (le_of_lt hr)) v) hi he
  simpa using h

end HeunSpectralTrees.Selection
