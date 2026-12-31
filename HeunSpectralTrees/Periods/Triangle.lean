module

public import HeunSpectralTrees.Periods.BlendNull
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Two beta splits on a nondegenerate triangle

In the affine coordinates based at the second root, the variables become
(x,(1-x)(1-y)). Each one-dimensional change preserves null sets away from
x = 1. This gives an area density without a boundary regularity assumption.
-/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real

variable {ξ η z : ℂ} {a b c d : ℝ}

theorem plane_null (u v w : ℂ) (hu : u ≠ 0) (L : ℂ →L[ℝ] ℝ) (h₁ : L u = 0)
    (h₂ : L v ≠ 0) {S : Set ℂ} (hS : volume S = 0) :
    ∀ᵐ p : ℝ × ℝ ∂volume, p.1 • u + p.2 • v + w ∉ S := by
  let f : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
    (LinearMap.id.smulRight u).coprod (LinearMap.id.smulRight v)
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    rintro ⟨x,y⟩ h
    change x • u + y • v = 0 at h
    have hh := congrArg (fun z => L z) h
    simp only [map_add,map_smul,h₁,mul_zero,zero_add,map_zero,smul_eq_mul] at hh
    have hy := (mul_eq_zero.mp hh).resolve_right h₂
    subst y
    rw [zero_smul,add_zero] at h
    rw [(smul_eq_zero.mp h).resolve_right hu]
    rfl
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Complex.equivRealProdCLM.symm.toLinearEquiv.finrank_eq).mp hi
  let e := (LinearEquiv.ofBijective f ⟨hi,hs⟩).toContinuousLinearEquiv
  have hVol : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hMap : Measure.IsAddHaarMeasure (Measure.map e volume) := e.isAddHaarMeasure_map volume
  have he : QuasiMeasurePreserving e volume volume :=
    ⟨e.continuous.measurable,Measure.absolutelyContinuous_isAddHaarMeasure _ _⟩
  have had := (quasiMeasurePreserving_add_right (volume : Measure ℂ) w).comp he
  exact had.ae (measure_eq_zero_iff_ae_notMem.mp hS)

theorem triangle_null (a b c d : ℝ) (hξη : ξ ≠ η) (L : ℂ →L[ℝ] ℝ)
    (hL : L ξ = L η) (hz : L z ≠ L η)
    {S : Set ℂ} (hS : volume S = 0) :
    ∀ᵐ x ∂betaMeasure a b, ∀ᵐ y ∂betaMeasure c d,
      blend ξ (x,blend η (y,z)) ∉ S := by
  have h := plane_null (ξ-η) (z-η) η (sub_ne_zero.mpr hξη) L
    (by rw [map_sub,hL,sub_self]) (by rw [map_sub]; exact sub_ne_zero.mpr hz) hS
  rw [Measure.volume_eq_prod] at h
  apply (beta_absolute a b).ae_le
  filter_upwards [Measure.ae_ae_of_ae_prod h, (show ∀ᵐ x : ℝ ∂volume, x ≠ 1 from measure_eq_zero_iff_ae_notMem.mp (measure_singleton (1:ℝ)))] with x hx hx1
  let T := {t : ℝ | x • (ξ-η) + t • (z-η) + η ∈ S}
  have ht : (volume : Measure ℝ) T = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr hx
  have hy := beta_affine_null c d 0 (1-x) (sub_ne_zero.mpr hx1.symm).symm ht
  filter_upwards [hy] with y hh
  change x • (ξ-η) + (y*0+(1-y)*(1-x)) • (z-η) + η ∉ S at hh
  convert hh using 2
  simp only [blend,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_zero,Complex.ofReal_mul]
  ring

theorem two_splits_absolute (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {μ : Measure ℂ} [IsProbabilityMeasure μ] (hξη : ξ ≠ η) (L : ℂ →L[ℝ] ℝ)
    (hL : L ξ = L η) (hμ : ∀ᵐ z ∂μ, L z ≠ L η) :
    betaBlend a b ξ (betaBlend c d η μ) ≪ volume := by
  have := isProbabilityMeasureBeta ha hb
  have := isProbabilityMeasureBeta hc hd
  have := blend_probability hc hd (μ := μ) η
  apply Measure.AbsolutelyContinuous.mk
  intro S hs hS
  rw [measure_eq_zero_iff_ae_notMem]
  apply (blend_ae_iff ha hb (P := fun z => z ∉ S) hs.compl).mpr
  let g (p : ℝ × ℝ) (z : ℂ) := blend ξ (p.1,blend η (p.2,z))
  have hm : MeasurableSet {p : (ℝ × ℝ) × ℂ | g p.1 p.2 ∉ S} :=
    (by unfold g; fun_prop : Measurable (fun p : (ℝ × ℝ) × ℂ => g p.1 p.2)) hs.compl
  have h : ∀ᵐ z ∂μ, ∀ᵐ p ∂(betaMeasure a b).prod (betaMeasure c d), g p z ∉ S := by
    filter_upwards [hμ] with z hz
    apply (Measure.ae_prod_iff_ae_ae (p := fun p => g p z ∉ S)
      ((by unfold g; fun_prop : Measurable (fun p => g p z)) hs.compl)).mpr
    exact triangle_null a b c d hξη L hL hz hS
  have h' := (Measure.ae_ae_comm (p := fun p z => g p z ∉ S) hm).mpr h
  filter_upwards [Measure.ae_ae_of_ae_prod h'] with x hx
  apply (blend_ae_iff hc hd (P := fun z => blend ξ (x,z) ∉ S)
    ((by fun_prop : Measurable (fun z => blend ξ (x,z))) hs.compl)).mpr
  exact hx

end HeunSpectralTrees.Periods
