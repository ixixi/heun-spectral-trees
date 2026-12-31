module

public import HeunSpectralTrees.Periods.RotationLocus
public import HeunSpectralTrees.Periods.JumpMeasure
public import HeunSpectralTrees.Periods.RotateRay

/-! # Rotated edges of the spectral tree -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {E : Set ℂ}

def analyticArcAt (E : Set ℂ) (t : ℂ) : Prop :=
  ∃ (φ : ℝ → ℂ) (U : Set ℝ), IsOpen U ∧ AnalyticOnNhd ℝ φ U ∧ InjOn φ U ∧
    ∀ᶠ z in 𝓝 t, z ∈ E → z ∈ φ '' U

theorem rotation_edge (hk : 2 ≤ k) (hd : Q.natDegree = k+1)
    (ha : ∀ t ∈ E, analyticArcAt E t) :
    ∃ D : Set ℂ, D.Countable ∧ ∀ b : ℂ, ‖b‖ = 1 → b ∉ D →
      (rotationLocus k Q b E).Countable := by
  choose! φ U hu hφ hi hc using ha
  let V := fun t => {z | z ∈ E → z ∈ φ t '' U t}
  obtain ⟨T,hT,ht,hv⟩ := (HereditarilyLindelofSpace.isLindelof E).elim_nhds_subcover V hc
  choose! D hd' hD using fun t (h : t ∈ E) => rotation_arc hk hd (hu _ h) (hφ _ h) (hi _ h)
  refine ⟨⋃ t ∈ T, D t,hT.biUnion (fun t h => hd' _ (ht _ h)),?_⟩
  intro b hb he
  have h (t : ℂ) (h : t ∈ T) : (rotationLocus k Q b (φ t '' U t)).Countable :=
    hD _ (ht _ h) b hb (fun h' => he (mem_iUnion₂.mpr ⟨t,h,h'⟩))
  refine (hT.biUnion h).mono ?_
  rintro z ⟨⟨u,hu',hz⟩,hp⟩
  obtain ⟨t,h₁,h₂⟩ := mem_iUnion₂.mp (hv hu')
  exact mem_iUnion₂.mpr ⟨t,h₁,⟨u,h₂ hu',hz⟩,hp⟩

theorem analyticArcAt.of_coordinate {w L : ℂ → ℂ} {r : ℝ} {t : ℂ}
    (hw : AnalyticOnNhd ℂ w (ball 0 r)) (hl : LeftInvOn L w (ball 0 r))
    (h : ∀ᶠ z in 𝓝 t, z ∈ E → L z ∈ ball 0 r ∧ (L z).re = 0 ∧ w (L z) = z) :
    analyticArcAt E t := by
  refine ⟨edgeCurve w,Ioo (-r) r,isOpen_Ioo,?_,?_,?_⟩
  · intro u hu
    have ha : AnalyticAt ℝ (fun v : ℝ => (v:ℂ)*Complex.I) u :=
      (Complex.ofRealCLM.analyticAt u).mul analyticAt_const
    exact ((hw _ (imaginary_mem_ball hu)).restrictScalars (𝕜 := ℝ)).comp (f := fun v : ℝ => (v:ℂ)*Complex.I) ha
  · intro u hu v hv he
    have h := hl.injOn (imaginary_mem_ball hu) (imaginary_mem_ball hv) he
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h)
  · filter_upwards [h] with z hz
    intro he
    obtain ⟨hu,hv,h₁⟩ := hz he
    have hi : ((L z).im:ℂ)*Complex.I = L z := by
      simpa [hv] using Complex.re_add_im (L z)
    refine ⟨(L z).im,?_,by rw [edgeCurve,hi,h₁]⟩
    rw [mem_ball,dist_zero_right,norm_eq_abs_im hv,abs_lt] at hu
    exact hu

theorem quartic_rotation_locus (hd : Q.natDegree = 4)
    (he : E ⊆ Geometry.spectralTree 3 Q) (ha : ∀ t ∈ E, analyticArcAt E t) :
    ∃ D : Set ℂ, D.Countable ∧ ∀ b : ℂ, ‖b‖ = 1 → b ∉ D →
      (b * ·) '' E ⊆ Geometry.spectralTree 3 (Q.scaleRoots b) ∧
      (rotationLocus 3 Q b E).Countable := by
  obtain ⟨D,hD,h⟩ := rotation_edge (k := 3) (by decide) hd ha
  refine ⟨D,hD,fun b hb h₀ => ⟨?_,h b hb h₀⟩⟩
  rw [rotation_tree hd hb]
  exact image_mono he

end HeunSpectralTrees.Periods
