module

public import HeunSpectralTrees.Periods.CalibratedSlope
public import HeunSpectralTrees.Periods.OpenSector
public import HeunSpectralTrees.Periods.HarmonicGap
public import HeunSpectralTrees.Periods.Winning
import Mathlib.Tactic.Ring

/-! # Auxiliary probabilities assign zero mass to sector boundaries -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {s : ℝ} {μ : ProbabilityMeasure ℂ}

theorem ray_auxiliary_cauchy (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) (hp : 0 < s) :
    γ s ∉ (μ : Measure ℂ).support ∧ cauchy μ (γ s) * deriv γ s = 1 := by
  obtain ⟨F,B,c,hf,h₀,hflat,hfin,hB,hmax⟩ := ray_affine_envelope hγ hk hd hm hs he hp
  obtain ⟨v,hv,hline⟩ := hγ.local_line hk hd hm hp hflat
  have hvel := (line_velocity hγ.2.1 hflat hline).self_of_nhds.2
  have heq (b) (hb : b ∈ B) (hb' : c b = auxiliaryPotential μ (γ s)) : v*b = 1 :=
    calibrated_slope hp hγ.2.1 h₀ hv hline
      (fun _ h ↦ ray_ascent hγ hk hd hQ hm hs he h) hmax hb (hB _ hb) hb'
  obtain ⟨a,ha,ha'⟩ := hmax.self_of_nhds.1
  have hc : c a = auxiliaryPotential μ (γ s) := by simpa [h₀] using ha'
  have h₁ := heq a ha hc
  have hne : v ≠ 0 := left_ne_zero_of_mul (h₁.trans_ne one_ne_zero)
  have hu := calibrated_near h₀ hf.continuousAt hfin hmax ha hc
    (fun b hb hb' ↦ mul_left_cancel₀ hne ((heq b hb hb').trans h₁.symm))
  let P := fun z ↦ (c a:ℂ) + F z * a
  have haP : AnalyticAt ℂ P (γ s) := analyticAt_const.add (hf.mul analyticAt_const)
  have hP : logKernel μ =ᶠ[𝓝 (γ s)] fun z ↦ (P z).re := by
    rw [(auxiliary_log_identity hk hd hm hs he).1]
    exact hu
  have hgap := harmonic_gap hs haP hP
  refine ⟨hgap,?_⟩
  have hh := potential_branch (A := -P) (c := 0) hs hgap haP.neg (by
    simpa only [Pi.neg_apply,neg_re,neg_neg,sub_zero] using hP)
  have hder : HasDerivAt P (deriv F (γ s)*a) (γ s) :=
    (hf.differentiableAt.hasDerivAt.mul_const a).const_add (c a:ℂ)
  rw [hh,hder.neg.deriv,neg_neg,mul_right_comm,hvel,h₁]

theorem auxiliary_ray_null (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    (μ : Measure ℂ) (range γ) = 0 := by
  let : NullSingletonClass (μ : Measure ℂ) := (auxiliary_log_identity hk hd hm hs he).2.2
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [(μ : Measure ℂ).support_mem_ae,
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton t (μ := (μ : Measure ℂ)))] with x hx hx'
  rintro ⟨r,rfl⟩
  rcases le_or_gt r 0 with hr|hr
  · exact hx' (hγ.1 _ hr)
  · exact (ray_auxiliary_cauchy hγ hk hd hQ hm hs he hr).1 hx

theorem auxiliary_frontier_null (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    (μ : Measure ℂ) (frontier (openSector γ δ)) = 0 :=
  measure_mono_null (frontier_openSector hγ hδ hk hd hQ hm) (measure_union_null
    (auxiliary_ray_null hγ hk hd hQ hm hs he) (auxiliary_ray_null hδ hk hd hQ hm hs he))

end HeunSpectralTrees.Periods
