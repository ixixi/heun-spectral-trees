module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Linear asymptotics when the derivative stabilizes -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Filter Set Metric
open scoped Topology

theorem slope_atTop_of_deriv {f D : ℝ → ℂ} {a : ℂ}
    (hd : ∀ᶠ s in atTop, HasDerivAt f (D s) s) (ht : Tendsto D atTop (𝓝 a)) :
    Tendsto (fun s : ℝ => f s / (s:ℂ)) atTop (𝓝 a) := by
  let F := fun s : ℝ => f s - a*(s:ℂ)
  have h (s : ℝ) (hs : HasDerivAt f (D s) s) : HasDerivAt F (D s-a) s := by
    have he : HasDerivAt (fun r : ℝ => a*(r:ℂ)) a s := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul a
    exact hs.sub he
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and
    (hd.and (Metric.tendsto_nhds.mp ht (ε/2) (half_pos he))))
  have hp := (hR R le_rfl).1
  filter_upwards [eventually_ge_atTop R,eventually_gt_atTop (‖F R‖/(ε/2))] with s hs hbig
  have hs₁ := hp.trans_le hs
  have h₁ := norm_image_sub_le_of_norm_deriv_le_segment' (f := F)
    (f' := fun u => D u-a) (a := R) (b := s) (C := ε/2)
    (fun u hu => (h u (hR u hu.1).2.1).hasDerivWithinAt)
    (fun u hu => by rw [← dist_eq_norm]; exact (hR u hu.1).2.2.le) s (right_mem_Icc.mpr hs)
  rw [dist_eq_norm,div_sub' (Complex.ofReal_ne_zero.mpr hs₁.ne'),mul_comm (s:ℂ),norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs₁,div_lt_iff₀ hs₁]
  change ‖F s‖ < ε*s
  linarith [norm_le_norm_sub_add (F s) (F R), (div_lt_iff₀ (half_pos he)).mp hbig,
    mul_pos he hp]

end HeunSpectralTrees.Geometry
