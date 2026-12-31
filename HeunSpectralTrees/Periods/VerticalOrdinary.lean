module

public import HeunSpectralTrees.Periods.StraightArm
public import HeunSpectralTrees.Periods.JumpPeriod
public import HeunSpectralTrees.Periods.JointTest
import Mathlib.Tactic.Linarith

/-! # The open vertical arm of the quartic star -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Geometry Planar Transfer Polynomial MeasureTheory Filter Set Complex
open scoped Topology

theorem positive_real_arm {z : ℂ} (hz : z ∈ radialStar 3) (h : 0 < z.re) : z.im = 0 := by
  obtain ⟨ζ,hp,hz⟩ := hz
  rw [segment_eq_image] at hz
  obtain ⟨s,hs,rfl⟩ := hz
  simp only [smul_zero,zero_add,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul] at h ⊢
  by_cases he : ζ = 1
  · simp [he]
  have hq : ζ^2 + (ζ + 1) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr he)
    rw [mul_zero,show (ζ-1)*(ζ^2+(ζ+1))=ζ^3-1 by ring,hp,sub_self]
  have hm : ‖ζ + 1‖ = 1 := by
    rw [show ζ+1 = -(ζ^2) from eq_neg_of_add_eq_zero_right hq,norm_neg,norm_pow,
      Complex.norm_eq_one_of_pow_eq_one hp (by decide),one_pow]
  have hl := re_le_norm (ζ+1)
  rw [add_re,one_re,hm] at hl
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hs.1 (by linarith : ζ.re ≤ 0)) h).elim

theorem vertical_ordinary (hF : FullOrientation 3)
    (hs : spectralTree 3 (X^4-X) = radialStar 3) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    ordinaryPoint 3 (X^4+C I*X) (I*x) := by
  let P := (X^4-X : ℂ[X])
  have hd : P.natDegree = 3+1 :=
    (natDegree_sub_eq_left_of_natDegree_lt (by simp)).trans (by simp)
  have hm : P.Monic := (monic_X_pow 4).sub_of_left (by simp)
  have hQ : (P.scaleRoots I).Monic := (monic_scaleRoots_iff I).mpr hm
  have h₁ : ∀ z, (P.scaleRoots I).rootMultiplicity z < 3 := by
    intro z
    rw [← mul_inv_cancel_left₀ I_ne_zero z,rootMultiplicity_scaleRoots P
      (show IsLeftRegular I from fun _ _ h => mul_left_cancel₀ I_ne_zero h)]
    exact arm_multiplicity (by decide) rfl hm _
  obtain ⟨ht,γ,δ,hγ,hδ,hn,_⟩ := quartic_arm_moments hx
  apply ordinary_of_straight (by decide) hF (g := fun v : ℝ => I*v)
    (by rw [← quartic_rotation,natDegree_scaleRoots,hd]) (quartic_rotation ▸ hQ)
    (quartic_rotation ▸ h₁) ht ⟨γ,δ,hγ,hδ,hn⟩ continuous_im
  have he : 0 < (I*x).im := by simpa using hx.1
  filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds he)] with z hz
  rw [← quartic_rotation,rotation_tree hd norm_I,hs]
  rintro ⟨w,hw,rfl⟩
  simp only [I_mul_im] at hz ⊢
  exact congrArg (I*·) (Complex.ext (by simp) (by simp [positive_real_arm hw hz]))

end HeunSpectralTrees.Periods
