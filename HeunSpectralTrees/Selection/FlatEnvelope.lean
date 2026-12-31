module

public import HeunSpectralTrees.Selection.ChartPrimitive
public import HeunSpectralTrees.Selection.FiniteSlope
public import HeunSpectralTrees.Selection.ConeGeometry
public import HeunSpectralTrees.Selection.Essential

/-!
# A subharmonic potential with finitely many unit slopes is locally an upper envelope
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Complex
open scoped ComplexConjugate

namespace HeunSpectralTrees.Selection

variable {F : ℂ → ℂ} {H : ℂ → ℝ} {U A : Set ℂ} {a x y : ℂ}

theorem ChartDerivative.mono {W : Set ℂ} (h : ChartDerivative H F U)
    (hw : W ⊆ U) : ChartDerivative H F W :=
  fun v p hc hp hs ↦ h v p hc hp (hs.trans hw)

theorem PositiveBarOn.mono {W : Set ℂ} (h : PositiveBarOn F U)
    (hw : W ⊆ U) : PositiveBarOn F W :=
  fun p hc hp hn hs ↦ h p hc hp hn (hs.trans hw)

theorem affine_slope_increase (ho : IsOpen U) (hc : Convex ℝ U) (hx : x ∈ U)
    (hm : Measurable F) (hi : LocallyIntegrable F volume)
    (hA : A.Finite) (hu : ∀ w ∈ A, ‖w‖ = 1)
    (hvalues : ∀ᵐ z ∂volume, z ∈ U → F z ∈ A)
    (hb : PositiveBarOn F U) (ha : a ∈ A) (he : essentialSlope F x a)
    (hH : LocallyIntegrable H volume) (hC : ContinuousOn H U)
    (hd : ChartDerivative H F U) (hy : y ∈ U) (hv : y-x ∈ slopeCone A a) :
    H y = H x + ((y-x)*a).re := by
  let S := {z ∈ U | z-x ∈ interior (slopeCone A a)}
  let T := {z ∈ U | z-x ∈ slopeCone A a}
  have hS : IsOpen S := ho.inter (isOpen_interior.preimage
    (continuous_id'.sub continuous_const))
  have hST : S ⊆ T := fun _ h ↦ ⟨h.1,interior_subset h.2⟩
  have hTS : T ⊆ closure S := fun _ h ↦ slope_region_closure hA hu ha ho h.1 h.2
  have hxT : x ∈ T := ⟨hx,by simp [slopeCone]⟩
  have hn : S.Nonempty := closure_nonempty_iff.mp ⟨x,hTS hxT⟩
  have hF : ∀ᵐ z ∂volume, z ∈ S → F z = a :=
    (finite_slope_cone ho hc hx hm hi hA hvalues hb he).mono fun _ h hz ↦ h hz.1 hz.2
  obtain ⟨c,hcst⟩ := chart_affine hS (convex_slope_region hc x A a) hn hH
    (hC.mono fun _ h ↦ h.1) (hd.mono fun _ h ↦ h.1) hF
  have hT : ContinuousOn (fun z ↦ H z - (a*z).re) T :=
    (hC.mono fun _ h ↦ h.1).sub (by fun_prop)
  have hconst := hcst.of_subset_closure hT continuousOn_const hST hTS
  have h₁ : H x - (a*x).re = c := hconst hxT
  have h₂ : H y - (a*y).re = c := hconst ⟨hy,hv⟩
  rw [mul_comm (y-x),mul_sub, sub_re]
  linarith

theorem local_flat_envelope (ho : IsOpen U) (hx : x ∈ U)
    (hm : Measurable F) (hi : LocallyIntegrable F volume)
    (hA : A.Finite) (hu : ∀ w ∈ A, ‖w‖ = 1)
    (hvalues : ∀ᵐ z ∂volume, z ∈ U → F z ∈ A)
    (hb : PositiveBarOn F U)
    (hH : LocallyIntegrable H volume) (hC : ContinuousOn H U)
    (hd : ChartDerivative H F U) :
    ∃ B : Set ℂ, B ⊆ A ∧ B.Finite ∧ B.Nonempty ∧
      ∀ᶠ y in 𝓝 x, IsGreatest ((fun a ↦ H x + ((y-x)*a).re) '' B) (H y) := by
  classical
  obtain ⟨B,r,hBA,hB,he,hr,hs,hval⟩ := essential_slopes_near ho hx hA hvalues
  have hf := hA.subset hBA
  refine ⟨B,hBA,hf,hB,?_⟩
  filter_upwards [ball_mem_nhds x hr] with y hy
  obtain ⟨a,ha,hbest⟩ := hf.exists_maximalFor (fun a ↦ ((y-x)*a).re) _ hB
  have hmax (b : ℂ) (hb : b ∈ B) : ((y-x)*b).re ≤ ((y-x)*a).re :=
    le_of_not_gt fun ht ↦ ht.not_ge (hbest hb ht.le)
  have hcone : y-x ∈ slopeCone B a := by
    intro b hb
    rw [mul_sub,sub_re,sub_nonpos]
    exact hmax b hb
  have h := affine_slope_increase isOpen_ball (convex_ball _ _) (mem_ball_self hr)
    hm hi hf (fun w hw ↦ hu w (hBA hw)) hval (hb.mono hs) ha (he _ ha) hH
    (hC.mono hs) (hd.mono hs) hy hcone
  refine ⟨⟨a,ha,h.symm⟩,?_⟩
  rintro w ⟨b,hb,rfl⟩
  rw [h]
  exact add_le_add_right (hmax b hb) _

end HeunSpectralTrees.Selection
