module

public import HeunSpectralTrees.Geometry.InnerForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Connectedness of the exterior slit -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open scoped Real

def exteriorSlit (R : ℝ) := {z : ℂ | R < ‖z‖ ∧ z ∈ Complex.slitPlane}

theorem exteriorSlit_open (R : ℝ) : IsOpen (exteriorSlit R) :=
  (isOpen_lt continuous_const continuous_norm).inter Complex.isOpen_slitPlane

theorem exteriorSlit_subset {R : ℝ} (hR : 1 ≤ R) : exteriorSlit R ⊆ innerSlit := by
  rintro z ⟨hz,h⟩
  by_cases he : z.im = 0
  · have hr : 0 < z.re := (show 0 < z.re ∨ z.im ≠ 0 from h).resolve_right (not_not.mpr he)
    have hnorm : ‖z‖ = z.re := by
      have h₁ := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr he)
      exact (congrArg (fun x : ℂ => ‖x‖) h₁.symm).trans (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr])
    left
    rw [Complex.sub_re,Complex.one_re]
    exact sub_pos.mpr (hR.trans_lt (hz.trans_eq hnorm))
  · right
    simpa using he

theorem exteriorSlit_connected {R : ℝ} (hR : 0 < R) : IsPreconnected (exteriorSlit R) := by
  let S := {z : ℂ | Real.log R < z.re} ∩ {z : ℂ | -π < z.im} ∩ {z : ℂ | z.im < π}
  have hc : Convex ℝ S := ((convex_halfSpace_re_gt _).inter
    (convex_halfSpace_im_gt _)).inter (convex_halfSpace_im_lt _)
  have he : exteriorSlit R = Complex.exp '' S := by
    ext z
    constructor
    · rintro ⟨hz,h⟩
      refine ⟨Complex.log z,⟨⟨?_,?_⟩,?_⟩,Complex.exp_log (Complex.slitPlane_ne_zero h)⟩
      · rw [mem_ofPred_eq,Complex.log_re]
        exact Real.log_lt_log hR hz
      · rw [mem_ofPred_eq,Complex.log_im]
        exact Complex.neg_pi_lt_arg _
      · rw [mem_ofPred_eq,Complex.log_im]
        exact lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi h)
    · rintro ⟨w,⟨⟨hw,h₁⟩,h₂⟩,rfl⟩
      refine ⟨?_,Complex.mem_slitPlane_iff_arg.mpr ⟨?_,Complex.exp_ne_zero _⟩⟩
      · rw [Complex.norm_exp]
        exact (Real.log_lt_iff_lt_exp hR).mp hw
      · have he' := congrArg Complex.im
          (Complex.log_exp (show -π < w.im from h₁) (show w.im ≤ π from le_of_lt h₂))
        rw [Complex.log_im] at he'
        exact ne_of_lt (he'.trans_lt h₂)
  rw [he]
  exact hc.isPreconnected.image _ Complex.continuous_exp.continuousOn

end HeunSpectralTrees.Geometry
