module

public import HeunSpectralTrees.Periods.Line
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Both sides of a supporting line near a point of a segment -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Metric Filter Complex Set
open scoped Topology

variable {t b x y : ℂ} {r : ℝ}

def rightSide (t b : ℂ) (r : ℝ) := ball t r ∩ {z | 0 < ((z-t)/b).re}

theorem rightSide_open (t b : ℂ) (r : ℝ) : IsOpen (rightSide t b r) :=
  isOpen_ball.inter (isOpen_lt continuous_const
    (by fun_prop : Continuous (fun z : ℂ => ((z-t)/b).re)))

theorem rightSide_convex (t b : ℂ) (r : ℝ) : Convex ℝ (rightSide t b r) := by
  have h : IsLinearMap ℝ (fun z : ℂ => (z/b).re) := by
    constructor
    · intro z w
      rw [add_div,add_re]
    intro a z
    rw [real_smul,mul_div_assoc,mul_re,ofReal_im,ofReal_re,zero_mul,sub_zero,smul_eq_mul]
  have he : {z : ℂ | 0 < ((z-t)/b).re} = {z : ℂ | (t/b).re < (z/b).re} := by
    ext z
    rw [mem_ofPred_eq,mem_ofPred_eq,sub_div,sub_re,sub_pos]
  rw [rightSide,he]
  exact (convex_ball _ _).inter (convex_halfSpace_gt h _)

theorem rightSide_nonempty (hb : b ≠ 0) (hr : 0 < r) : (rightSide t b r).Nonempty := by
  have h : Tendsto (fun v : ℝ => t + (v:ℂ)*b) (𝓝[>] 0) (𝓝 t) := by
    have h' : ContinuousAt (fun v : ℝ => t + (v:ℂ)*b) 0 := by fun_prop
    simpa using h'.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨v,hv,hv'⟩ := (Eventually.and (show ∀ᶠ v in 𝓝[>] (0:ℝ), 0 < v from self_mem_nhdsWithin) (h.eventually (ball_mem_nhds _ hr))).exists
  refine ⟨t+v*b,hv',?_⟩
  change 0 < ((t+v*b-t)/b).re
  rw [add_sub_cancel_left,mul_div_cancel_right₀ _ hb,ofReal_re]
  exact hv

theorem segment_line (ht : t ∈ segment ℝ x y) (hb : b ≠ 0) (hv : y-x = I*b) :
    ∀ z ∈ segment ℝ x y, ((z-t)/b).re = 0 := by
  rw [segment_eq_image'] at ht ⊢
  obtain ⟨v,_,rfl⟩ := ht
  rintro _ ⟨u,_,rfl⟩
  rw [add_sub_add_left_eq_sub,hv,real_smul,real_smul,← sub_mul,← mul_assoc,
    mul_div_cancel_right₀ _ hb]
  simp

end HeunSpectralTrees.Periods
