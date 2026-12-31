module

public import HeunSpectralTrees.Periods.StarLaw
public import HeunSpectralTrees.Periods.ProblemThree

/-! # Identification of the star law using the surrounding spectral tree -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Geometry Polynomial MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real

variable {k : ℕ} (A : Operator k)

theorem radial_moment (hk : 2 ≤ k) (j : ℕ) :
    (∫ p, radialSample k p ^ (k*j) ∂radialInput k) =
      (∫ x : ℝ, (x:ℂ)^(k*j) ∂betaMeasure 1 (k:ℝ)⁻¹) *
      ∫ y : ℝ, (y:ℂ)^j ∂betaMeasure (k:ℝ)⁻¹ (1-(k:ℝ)⁻¹) := by
  obtain ⟨ha,hb⟩ := star_parameters hk
  have := isProbabilityMeasureBeta zero_lt_one ha
  have := isProbabilityMeasureBeta ha hb
  rw [radialInput,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [(radialInput k).support_mem_ae] with p hp
  rw [radialInput,product_support,beta_support zero_lt_one ha,beta_support ha hb] at hp
  have hy : ((p.2 ^ (k:ℝ)⁻¹ : ℝ):ℂ)^(k*j) = (p.2:ℂ)^j := by
    rw [← Complex.ofReal_pow,pow_mul,Real.rpow_inv_natCast_pow hp.2.1 (by omega : k ≠ 0),
      Complex.ofReal_pow]
  simp only [radialSample,Complex.ofReal_mul,mul_pow,hy]

theorem starLaw_moment (hk : 2 ≤ k) (hQ : A.Q k = X^(k+1)-X) (m : ℕ) :
    (∫ z, z^m ∂starLaw k) = A.moment m := by
  have hk' : 0 < k := by omega
  have := direction_probability hk'
  have := radial_probability hk
  rw [starLaw,integral_map (starSample_continuous k).measurable.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun z : ℂ => z^m) _)]
  simp only [starSample,starInput,mul_pow]
  rw [integral_prod_mul (fun z : ℂ => z^m) (fun p => radialSample k p ^ m),
    direction_moment hk']
  by_cases h : k ∣ m
  · rw [ite_eq_left h,one_mul]
    obtain ⟨j,rfl⟩ := h
    rw [radial_moment hk,star_beta_product A hQ hk]
  · rw [ite_eq_right h,zero_mul,star_moment_zero A hQ h]

theorem starLaw_solves (hk : 2 ≤ k) (hQ : A.Q k = X^(k+1)-X) :
    solvesExterior k (A.Q k) (starLaw k) := by
  have := star_probability hk
  exact solves_of_moments A hk ((star_support hk).symm ▸ star_compact hk)
    (starLaw_moment A hk hQ)

theorem star_from_selection (hk : 2 ≤ k) (hQ : A.Q k = X^(k+1)-X)
    {μ : ProbabilityMeasure ℂ} (hw : Tendsto A.spectralMeasure atTop (𝓝 μ))
    (hs : (μ : Measure ℂ).support = spectralTree k (A.Q k))
    (hc : IsPreconnected (spectralTree k (A.Q k))ᶜ)
    (hz : volume (spectralTree k (A.Q k)) = 0) :
    (μ : Measure ℂ) = starLaw k ∧ spectralTree k (A.Q k) = radialStar k := by
  have := star_probability hk
  have ha : Operator.CoefficientsTendsto (fun _ => A) A :=
    fun _ _ _ _ => tendsto_const_nhds
  have hm := (ha.admissible_limit hk tendsto_id hw).1.2.1
  have ht : IsCompact (spectralTree k (A.Q k)) := hs ▸ hm
  have hh : (starLaw k).support ⊆ spectralTree k (A.Q k) :=
    (star_support hk).le.trans (star_subset_tree hk hQ A.degree_top A.monic)
  have he := measure_eq_of_exterior hk A.degree_top A.monic ht hc hz hs.le hh
    (weak_limit_solves A hk hw) (starLaw_solves A hk hQ)
  exact ⟨he,hs.symm.trans ((congrArg Measure.support he).trans (star_support hk))⟩

end HeunSpectralTrees.Periods
