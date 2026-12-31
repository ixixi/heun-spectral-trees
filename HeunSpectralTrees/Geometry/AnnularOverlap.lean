module

public import HeunSpectralTrees.Geometry.AnnularFull
public import HeunSpectralTrees.Geometry.SlitPatch
public import HeunSpectralTrees.Geometry.ExteriorSlit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continuing the annular primitive along the two sides of the slit -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open scoped Real
variable {k m : ℕ} {H : ℂ → ℂ} {b L w : ℂ} {V R : AnnularPair → ℂ} {r M : ℝ}

theorem annular_overlap_connected (hr : 0 < r) (hM : 0 < M) :
    IsPreconnected (exteriorSlit r ∩ ball (0:ℂ) M) := by
  let S := {z : ℂ | Real.log r < z.re} ∩ {z : ℂ | z.re < Real.log M} ∩
    {z : ℂ | -π < z.im} ∩ {z : ℂ | z.im < π}
  have hc : Convex ℝ S := (((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
    (convex_halfSpace_im_gt _)).inter (convex_halfSpace_im_lt _)
  have he : exteriorSlit r ∩ ball (0:ℂ) M = Complex.exp '' S := by
    ext z
    constructor
    · rintro ⟨⟨hz,h⟩,hm⟩
      rw [mem_ball,dist_zero_right] at hm
      refine ⟨Complex.log z,⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,Complex.exp_log (Complex.slitPlane_ne_zero h)⟩
      · rw [mem_ofPred_eq,Complex.log_re]
        exact Real.log_lt_log hr hz
      · rw [mem_ofPred_eq,Complex.log_re]
        exact Real.log_lt_log (hr.trans hz) hm
      · rw [mem_ofPred_eq,Complex.log_im]
        exact Complex.neg_pi_lt_arg _
      · rw [mem_ofPred_eq,Complex.log_im]
        exact lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi h)
    · rintro ⟨u,⟨⟨⟨hu,hM'⟩,h₁⟩,h₂⟩,rfl⟩
      refine ⟨⟨?_,Complex.mem_slitPlane_iff_arg.mpr ⟨?_,Complex.exp_ne_zero _⟩⟩,?_⟩
      · rw [Complex.norm_exp]
        exact (Real.log_lt_iff_lt_exp hr).mp hu
      · have he' := congrArg Complex.im
          (Complex.log_exp (show -π < u.im from h₁) (show u.im ≤ π from le_of_lt h₂))
        rw [Complex.log_im] at he'
        exact ne_of_lt (he'.trans_lt h₂)
      · rw [mem_ball,dist_zero_right,Complex.norm_exp]
        exact (Real.lt_log_iff_exp_lt hM).mp hM'
  rw [he]
  exact hc.isPreconnected.image _ Complex.continuous_exp.continuousOn

theorem annular_point_inner (hL : Complex.exp L = b) (hw : w ≠ 0) :
    annularPoint b (L+Complex.log w) = (b*w,w⁻¹) := by
  have hb : b ≠ 0 := hL ▸ Complex.exp_ne_zero _
  rw [annularPoint,Complex.exp_neg,Complex.exp_add,hL,Complex.exp_log hw,mul_inv,
    mul_inv_cancel_left₀ hb]

theorem annular_inner_deriv (hL : Complex.exp L = b) (hw : w ∈ Complex.slitPlane)
    (h : SolvesDilation (collisionExponent k m) (annularForm k H) V R (b*w,w⁻¹)) :
    HasDerivAt (fun z => annularValue (collisionExponent k m) V R b (L+Complex.log z))
      (Complex.exp ((collisionExponent k m:ℂ)*L)*perturbedForm k m H b w) w := by
  have hn := Complex.slitPlane_ne_zero hw
  rw [← annular_point_inner hL hn] at h
  convert! (annularValue_deriv h).comp w ((Complex.hasDerivAt_log hw).const_add L) using 1
  rw [annular_point_inner hL hn,annularForm,perturbedForm,binomialRoot,innerForm,
    Complex.cpow_sub _ _ hn,Complex.cpow_one,Complex.cpow_def_of_ne_zero hn,
    mul_add (collisionExponent k m:ℂ) L,Complex.exp_add]
  rw [mul_comm (Complex.log w) (collisionExponent k m:ℂ)]
  ring

end HeunSpectralTrees.Geometry
