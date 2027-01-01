module

public import HeunSpectralTrees.Finite.LowPrimitive

@[expose] public section

/-! # Green's formula in each open sector -/

namespace HeunSpectralTrees.Finite.Low

open MeasureTheory Set Filter Topology Complex ContinuousLinearMap
open scoped ComplexConjugate

noncomputable section

def fluxForm (F : ℂ → ℂ) (z : ℂ) := conj (sectorPrimitive F z) * F z

def areaBar (G : ℂ → ℂ) (z : ℂ) :=
  I • fderiv ℝ G z 1 - fderiv ℝ G z I

variable {F : ℂ → ℂ} {a b u v : ℝ}

theorem areaBar_mul {G H : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ G z) (hh : DifferentiableAt ℝ H z) :
    areaBar (fun w => G w * H w) z = areaBar G z * H z + G z * areaBar H z := by
  have h := hg.hasFDerivAt.fun_mul hh.hasFDerivAt
  simp only [areaBar,h.fderiv,add_apply,smul_apply,smul_eq_mul]
  ring

theorem areaBar_analytic {z : ℂ} (h : DifferentiableAt ℂ F z) : areaBar F z = 0 := by
  rw [areaBar,(h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  change I*((1:ℂ)*deriv F z) - I*deriv F z = 0
  ring

theorem areaBar_conj {z c : ℂ} (h : HasDerivAt F c z) :
    areaBar (fun w => conj (F w)) z = 2*I*conj c := by
  have ht := conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
    (h.hasFDerivAt.restrictScalars ℝ)
  have hf : fderiv ℝ (fun w => conj (F w)) z = _ := ht.fderiv
  rw [areaBar,hf]
  change I*conj ((1:ℂ)*c) - conj (I*c) = _
  rw [map_mul _ I,conj_I,one_mul]
  ring

theorem SectorData.flux_deriv (d : SectorData F a b) {z : ℂ} (hz : z.im ∈ Ioo a b) :
    DifferentiableAt ℝ (fluxForm F) z ∧
      areaBar (fluxForm F) z = 2*I*((‖F z‖^2 : ℝ):ℂ) := by
  have hf := (d.interior z hz).1
  have hg := d.primitive_deriv hz
  have hc : DifferentiableAt ℝ (fun w => conj (sectorPrimitive F w)) z :=
    conjCLE.toContinuousLinearMap.differentiableAt.comp z
      (hg.differentiableAt.restrictScalars ℝ)
  refine ⟨hc.mul (hf.restrictScalars ℝ),?_⟩
  unfold fluxForm
  rw [areaBar_mul hc (hf.restrictScalars ℝ),areaBar_analytic hf,areaBar_conj hg,
    Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  ring

theorem SectorData.stokes (d : SectorData F a b) (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b)
    (s t : ℝ) :
    (∫ x in s..t, fluxForm F (x+u*I)) - (∫ x in s..t, fluxForm F (x+v*I)) +
      I*(∫ y in u..v, fluxForm F (t+y*I)) - I*(∫ y in u..v, fluxForm F (s+y*I)) =
      2*I*((∫ x in s..t, ∫ y in u..v, ‖F (x+y*I)‖^2 : ℝ):ℂ) := by
  have hi : IntegrableOn (areaBar (fluxForm F)) (uIcc s t ×ℂ uIcc u v) := by
    have hf : ContinuousOn F (uIcc s t ×ℂ uIcc u v) := fun z hz =>
      (d.interior z (between_interior hu hv hz.2)).1.continuousAt.continuousWithinAt
    apply ContinuousOn.integrableOn_compact (isCompact_uIcc.reProdIm isCompact_uIcc)
    apply ContinuousOn.congr (f := fun z => 2*I*((‖F z‖^2 : ℝ):ℂ))
    · exact continuousOn_const.mul (continuous_ofReal.comp_continuousOn (hf.norm.pow 2))
    exact fun z hz => (d.flux_deriv (between_interior hu hv hz.2)).2
  have hh := integral_boundary_rect_of_differentiableOn_real (fluxForm F)
    (⟨s,u⟩:ℂ) (⟨t,v⟩:ℂ) (fun z hz =>
      (d.flux_deriv (between_interior hu hv hz.2)).1.differentiableWithinAt) hi
  apply hh.trans
  rw [← intervalIntegral.integral_ofReal,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [← intervalIntegral.integral_ofReal,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y hy
  exact (d.flux_deriv (z := (x:ℂ)+y*I) (by simpa using between_interior hu hv hy)).2

end
end HeunSpectralTrees.Finite.Low
