module

public import HeunSpectralTrees.LowRadial.Bending
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-! # Inverse charts and the two end germs of an interpolated path -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E]

theorem local_chart {F : E → E} (hF : ContDiffAt ℂ 1 F 0)
    (hinj : Function.Injective (fderiv ℂ F 0)) :
    ∃ g : E → E, ContDiffAt ℂ 1 g (F 0) ∧ ∀ᶠ c in 𝓝 (0:E), g (F c) = c := by
  let L := fderiv ℂ F 0
  have hsurj : Function.Surjective L := (LinearMap.injective_iff_surjective
    (f := L.toLinearMap)).mp hinj
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)
  have hd : HasFDerivAt F (e : E →L[ℂ] E) 0 := hF.differentiableAt_one.hasFDerivAt
  refine ⟨_,hF.to_localInverse hd one_ne_zero,?_⟩
  exact (hF.hasStrictFDerivAt' hd one_ne_zero).eventually_left_inverse

theorem scalar_analytic {f : ℂ → ℂ} {t : ℝ} (h : ContDiffAt ℂ 1 f (t:ℂ)) :
    AnalyticAt ℝ (fun x : ℝ => f x) t := by
  have hx : ∀ᶠ x in 𝓝 (t:ℂ), DifferentiableAt ℂ f x :=
    (h.eventually (by simp)).mono fun _ hu => hu.differentiableAt_one
  have ha : AnalyticAt ℂ f (t:ℂ) := DifferentiableOn.analyticAt
    (s := {x | DifferentiableAt ℂ f x}) (fun _ he => he.differentiableWithinAt) hx
  have ha' : AnalyticAt ℝ f (t:ℂ) := ha.restrictScalars
  exact ha'.comp (ofRealCLM.analyticAt t)

theorem patch_interval {Y : ℝ → ℂ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∃ y : ℝ → ℂ, AnalyticAt ℝ y t ∧ y =ᶠ[𝓝[Icc (0:ℝ) 1] t] Y) :
    ∃ Z : ℝ → ℂ, AnalyticOnNhd ℝ Z (Icc 0 1) ∧ EqOn Z Y (Icc 0 1) := by
  obtain ⟨a,ha,he⟩ := h 0 (by simp)
  obtain ⟨b,hb,hf⟩ := h 1 (by simp)
  let Z := fun u : ℝ => if u < 0 then a u else if 1 < u then b u else Y u
  have hZ : EqOn Z Y (Icc 0 1) := fun t ht => by
    simp [Z,not_lt.mpr ht.1,not_lt.mpr ht.2]
  refine ⟨Z,fun t ht => ?_,hZ⟩
  rcases ht.1.eq_or_lt with rfl|hl
  · apply ha.congr
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff] at he
    filter_upwards [he,gt_mem_nhds zero_lt_one] with u hu hu'
    by_cases hu0 : u < 0
    · simp [Z,hu0]
    have huI : u ∈ Icc (0:ℝ) 1 := ⟨not_lt.mp hu0,hu'.le⟩
    exact (hu huI).trans (hZ huI).symm
  rcases ht.2.eq_or_lt with rfl|hr
  · apply hb.congr
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff] at hf
    filter_upwards [hf,lt_mem_nhds zero_lt_one] with u hu hu'
    by_cases hu1 : 1 < u
    · simp [Z,hu1,not_lt.mpr hu'.le]
    have huI : u ∈ Icc (0:ℝ) 1 := ⟨hu'.le,not_lt.mp hu1⟩
    exact (hu huI).trans (hZ huI).symm
  obtain ⟨y,hy,hy'⟩ := h t ht
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hl hr)] at hy'
  exact hy.congr (hy'.trans (eventually_of_mem (Icc_mem_nhds hl hr) fun _ he => (hZ he).symm))

end
end HeunSpectralTrees.LowRadial
