module

public import HeunSpectralTrees.LowRadial.Axis
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! # Boundary values of real powers from either side of the cut -/

namespace HeunSpectralTrees.Finite.Low

open Complex Filter Set Topology
open scoped Real

noncomputable section

theorem edge_positive {f : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 (x:ℂ))) (p : ℝ) :
    Tendsto (fun A => (f A) ^ (p:ℂ)) (𝓝[>] 0) (𝓝 ((|x| ^ p : ℝ) : ℂ)) := by
  rw [abs_of_pos hx,Complex.ofReal_cpow hx.le]
  exact (continuousAt_cpow_const (a := (x:ℂ)) (b := (p:ℂ)) (Or.inl hx)).tendsto.comp hf

theorem edge_log {f : ℝ → ℂ} {x : ℝ} (hx : x < 0)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 (x:ℂ))) (p : ℝ) {a : ℂ}
    (hl : Tendsto (fun A => log (f A)) (𝓝[>] 0) (𝓝 ((Real.log ‖(x:ℂ)‖:ℂ)+a))) :
    Tendsto (fun A => (f A) ^ (p:ℂ)) (𝓝[>] 0)
      (𝓝 (exp (a*p)*((|x| ^ p : ℝ):ℂ))) := by
  have hp : 0 < |x| := abs_pos.mpr hx.ne
  have h := (Complex.continuous_exp.tendsto _).comp
    (hl.mul (tendsto_const_nhds (x := (p:ℂ))))
  rw [add_mul,Complex.exp_add,Complex.norm_real, Real.norm_eq_abs,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hp, mul_comm] at h
  apply h.congr'
  filter_upwards [hf.eventually (eventually_ne_nhds (show (x:ℂ) ≠ 0 from ofReal_ne_zero.mpr hx.ne))]
    with A hA
  exact (cpow_def_of_ne_zero hA _).symm

theorem edge_upper {f : ℝ → ℂ} {x : ℝ} (hx : x < 0)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 (x:ℂ))) (p : ℝ)
    (h : ∀ᶠ A in 𝓝[>] (0:ℝ), 0 ≤ (f A).im) :
    Tendsto (fun A => (f A) ^ (p:ℂ)) (𝓝[>] 0)
      (𝓝 (exp (π*I*p)*((|x| ^ p : ℝ):ℂ))) := by
  apply edge_log hx hf
  exact (tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := x) hx rfl).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hf,h⟩)

theorem edge_lower {f : ℝ → ℂ} {x : ℝ} (hx : x < 0)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 (x:ℂ))) (p : ℝ)
    (h : ∀ᶠ A in 𝓝[>] (0:ℝ), (f A).im < 0) :
    Tendsto (fun A => (f A) ^ (p:ℂ)) (𝓝[>] 0)
      (𝓝 (exp (-(π*I)*p)*((|x| ^ p : ℝ):ℂ))) := by
  apply edge_log hx hf
  rw [← sub_eq_add_neg]
  exact (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := x) hx rfl).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hf,h⟩)

end
end HeunSpectralTrees.Finite.Low
