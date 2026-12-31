module

public import HeunSpectralTrees.Periods.JumpMeasure

/-! # Mass on a closed subinterval in a normal coordinate -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Periods Complex Filter Set MeasureTheory Metric
open scoped Topology Real

variable {μ : Measure ℂ} {t : ℂ} {x y r d : ℝ} {w : ℂ → ℂ}
    {z : ℝ → ℂ} {f : ℝ → ℝ}

theorem restricted_push_mass {U : Set ℝ} {g : ℝ → ℂ}
    (hm : MeasurableSet U) (hg : ContinuousOn g U) (hi : InjOn g U)
    (he : (ENNReal.ofReal (2*π) • μ).restrict (ball t d) =
      ((volume.restrict U).map g).restrict (ball t d))
    (hz : ContinuousOn z (Icc x y)) (hb : MapsTo z (Icc x y) (ball t d))
    (hf : MapsTo f (Icc x y) U) (hv : ∀ a ∈ Icc x y, g (f a) = z a)
    (hx : x ≤ y) (hc : ContinuousOn f (Icc x y)) (ho : MonotoneOn f (Icc x y)) :
    μ.real (z '' Icc x y) = (f y-f x)/(2*π) := by
  have hme := (isCompact_Icc.image_of_continuousOn hz).measurableSet
  have hh := DFunLike.congr_fun he (z '' Icc x y)
  rw [Measure.restrict_apply hme,Measure.restrict_apply hme, inter_eq_left.mpr hb.image_subset,
    Measure.smul_apply,smul_eq_mul,Measure.map_apply_of_aemeasurable (hg.aemeasurable hm) hme,
    Measure.restrict_apply' hm] at hh
  have hpre : g ⁻¹' (z '' Icc x y) ∩ U = f '' Icc x y := by
    ext u
    constructor
    · rintro ⟨⟨a,ha,he⟩,hu⟩
      exact ⟨a,ha,hi (hf ha) hu ((hv _ ha).trans he)⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,ha,(hv _ ha).symm⟩,hf ha⟩
  rw [hpre,hc.image_Icc_of_monotoneOn hx ho,Real.volume_Icc] at hh
  have h := congrArg ENNReal.toReal hh
  have hn := ho (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hn)] at h
  rw [eq_div_iff (by positivity : 2*π ≠ 0),mul_comm]
  exact h

end HeunSpectralTrees.Planar
