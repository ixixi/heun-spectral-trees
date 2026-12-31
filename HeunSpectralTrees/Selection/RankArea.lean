module

public import HeunSpectralTrees.Selection.RankComponent
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# A finite family of shortest rays has zero planar area
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology Metric Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ : ℝ → ℂ}

theorem area_zero_ray (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    volume (range γ) = 0 := by
  let L := {z : ℂ | z.im = 0 ∧ 0 < z.re}
  have hl : volume L = 0 := by
    have h : volume ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,mul_zero]
    have h' := Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((MeasurableSet.univ.prod (measurableSet_singleton (0:ℝ))).nullMeasurableSet)
    apply measure_mono_null _ (h'.trans h)
    exact fun z hz ↦ ⟨mem_univ _,hz.1⟩
  have hg : DifferentiableOn ℝ (fun z : ℂ ↦ γ z.re) L :=
    fun z hz ↦ ((hγ.differentiableAt hk hd hm hz.2).comp z
      Complex.reCLM.differentiableAt).differentiableWithinAt
  have hi := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hg hl
  apply measure_mono_null _ (measure_union_null (measure_singleton t) hi)
  rintro _ ⟨s,rfl⟩
  rcases le_or_gt s 0 with h|h
  · exact Or.inl (hγ.1 s h)
  · exact Or.inr ⟨(s:ℂ),⟨rfl,h⟩,rfl⟩

theorem ae_rayComplement {ι : Type*} [Finite ι] {Γ : ι → ℝ → ℂ}
    (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    ∀ᵐ z ∂volume, z ∈ rayComplement Γ :=
  ae_all_iff.mpr fun i ↦ measure_eq_zero_iff_ae_notMem.mp (area_zero_ray (hγ i) hk hd hm)

end HeunSpectralTrees.Selection
