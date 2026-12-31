module

public import HeunSpectralTrees.Geometry.SimpleTip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quadratic departure and the reciprocal estimate at a simple root -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {a c : ℂ}

theorem simple_deviation (h₀ : γ 0 = ξ) (hc : Continuous γ)
    (hd : ∀ s > 0, DifferentiableAt ℝ γ s)
    (hx : Tendsto (fun s : ℝ => (γ s-ξ)/(s:ℂ)) (𝓝[>] 0) (𝓝 a))
    (hv : Tendsto (fun s : ℝ => (deriv γ s-a)/(s:ℂ)) (𝓝[>] 0) (𝓝 c)) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℝ in 𝓝[>] 0, ‖γ s - ξ - a*s‖ ≤ C*s*s := by
  let C := ‖c‖+1
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨r,hr,h⟩ := Metric.mem_nhdsWithin_iff.mp
    (hv.norm.eventually (gt_mem_nhds (lt_add_one _)))
  let f := fun s : ℝ => γ s-ξ-a*s
  have hf : Continuous f := (hc.sub continuous_const).sub (continuous_const.mul Complex.continuous_ofReal)
  have hf₀ : f 0 = 0 := by simp [f,h₀]
  have hd₀ : HasDerivWithinAt f 0 (Ici 0) 0 := by
    apply HasDerivWithinAt.Ici_of_Ioi
    apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mpr
    have h := hx.sub_const a
    rw [sub_self] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope,sub_zero,hf₀,vsub_eq_sub,sub_zero,Complex.real_smul,Complex.ofReal_inv]
    have hn := Complex.ofReal_ne_zero.mpr (show 0 < s from hs).ne'
    unfold f
    field_simp
  have hd' (s : ℝ) (hs : 0 < s) : HasDerivAt f (deriv γ s - a) s := by
    have he : HasDerivAt (fun r : ℝ => a*(r:ℂ)) a s := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul a
    exact ((hd _ hs).hasDerivAt.sub_const ξ).sub he
  refine ⟨C,hC,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  have hh := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f := f) (f' := fun x => if x = 0 then 0 else deriv γ x-a)
    (a := 0) (b := s) (C := C*s) hf.continuousOn
    (fun x hx => by
      split
      · next he => subst x; exact hd₀
      · next he => exact (hd' x (hx.1.lt_of_ne (Ne.symm he))).hasDerivWithinAt)
    (fun x hx => by
      split
      · rw [norm_zero]
        exact mul_nonneg hC.le hs.1.le
      · next he =>
        have hp := hx.1.lt_of_ne (Ne.symm he)
        have hu : ‖(deriv γ x-a)/(x:ℂ)‖ < C :=
          h ⟨by rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hp]; exact hx.2.trans hs.2,hp⟩
        rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at hu
        exact (div_lt_iff₀ hp).mp hu |>.le.trans (mul_le_mul_of_nonneg_left hx.2.le hC.le))
    s (right_mem_Icc.mpr hs.1.le)
  rw [hf₀,sub_zero,sub_zero] at hh
  exact hh

end HeunSpectralTrees.Geometry
