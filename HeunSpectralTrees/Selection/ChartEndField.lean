module

public import HeunSpectralTrees.Selection.Outside
public import HeunSpectralTrees.Selection.ZeroMeasures
public import HeunSpectralTrees.Geometry.Regular
public import HeunSpectralTrees.Periods.Mass

/-!
# Identifying the branch of the auxiliary Cauchy transform at infinity
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Set Polynomial Bornology
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {μ : ProbabilityMeasure ℂ}

theorem auxiliary_regular_eq
    (hz : z ∉ (μ : Measure ℂ).support) (hq : Q.eval z ≠ 0)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    cauchy μ z ^ k = (z-t)/Q.eval z := by
  let U := (μ : Measure ℂ).supportᶜ ∩ {u | Q.eval u ≠ 0}
  have ho : IsOpen U := Measure.isOpen_compl_support.inter
    (isOpen_ne_fun Q.continuous continuous_const)
  have hc : ContinuousOn (cauchy μ) U :=
    fun _ hu ↦ (hasDerivAt_cauchy hu.1).continuousAt.continuousWithinAt
  have hr : ContinuousOn (fun u ↦ (u-t)/Q.eval u) U :=
    (continuous_id.sub continuous_const).continuousOn.div Q.continuous.continuousOn
      (fun _ hu ↦ hu.2)
  exact Measure.eqOn_open_of_ae_eq (μ := volume) (ae_restrict_of_ae he)
    ho (hc.pow k) hr (show z ∈ U from ⟨hz,hq⟩)

theorem auxiliary_end_field (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    ∀ᶠ z in cobounded ℂ, z * cauchy μ z = endFactor k Q t z⁻¹ := by
  have h₁ : Tendsto (fun z ↦ z * cauchy μ z) (cobounded ℂ) (𝓝 1) := by
    simpa only [probReal_univ,Complex.ofReal_one,cauchy] using Periods.cauchy_mass_limit hs
  have h₂ : Tendsto (fun z ↦ endFactor k Q t z⁻¹) (cobounded ℂ) (𝓝 1) := by
    simpa only [endFactor_zero k hQ t, Function.comp_def] using
      (endFactor_differentiable k hQ t).continuousAt.tendsto.comp
        (tendsto_inv₀_cobounded (α := ℂ))
  have h₃ := (hasStrictDerivAt_id (1:ℂ)).pow k
  have hn : (k:ℂ) * (id (1:ℂ)) ^ (k-1) * 1 ≠ 0 := by simp [hk.ne']
  have hleft := h₃.eventually_left_inverse hn
  have hq : ∀ᶠ z in cobounded ℂ, Q.eval z ≠ 0 := by
    filter_upwards [show ∀ᶠ z in cobounded ℂ, z ∉ Q.roots.toFinset from
      Q.roots.toFinset.finite_toSet.isBounded] with z hz
    exact fun h ↦ hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ.ne_zero).mpr h))
  filter_upwards [h₁.eventually hleft,h₂.eventually hleft,show ∀ᶠ z in cobounded ℂ,
    z ∉ (μ : Measure ℂ).support from hs.isBounded,
    eventually_ne_cobounded 0,hq] with z hz₁ hz₂ hz₃ hz₄ hz₅
  have hpow : (z*cauchy μ z)^k = endFactor k Q t z⁻¹ ^ k := by
    rw [mul_pow,auxiliary_regular_eq hz₃ hz₅ he,← endFactor_inv hd t hz₄,
      one_div,Complex.cpow_nat_inv_pow _ hk.ne',mul_div_assoc]
  exact hz₁.symm.trans ((congrArg _ hpow).trans hz₂)

end HeunSpectralTrees.Selection
