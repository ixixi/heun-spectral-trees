module

public import HeunSpectralTrees.Main.OuterHeight
import Mathlib.Tactic.Ring

/-! # The additive normalization at infinity -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator
open Filter Topology Bornology Geometry

variable {k : ℕ} (A : Operator k)

theorem height_minus_log (hm : ∀ z, (A.Q k).rootMultiplicity z < k) :
    Tendsto (fun t => metricHeight k (A.Q k) t - Real.log ‖t‖) (cobounded ℂ)
      (𝓝 (heightConstant k)) := by
  obtain ⟨u,hu,hn⟩ := (A.radialRemainder_integral.and (eventually_ne_cobounded 0)).exists
  have hs := summable_norm_iff.mpr hu.summable
  have hh (m : ℕ) : Tendsto (fun t : ℂ => A.moment (m+1)/t^(m+1)/(m+1))
      (cobounded ℂ) (𝓝 0) := by
    simpa only [div_eq_mul_inv,inv_pow,zero_pow (Nat.succ_ne_zero m),mul_zero,zero_mul]
      using ((tendsto_const_nhds (x:=A.moment (m+1))).mul
        ((tendsto_inv₀_cobounded (α:=ℂ)).pow (m+1))).div_const ((m:ℂ)+1)
  have ht := tendsto_tsum_of_dominated_convergence
    (f:=fun t : ℂ => fun m : ℕ => A.moment (m+1) / t^(m+1) / (m+1))
    (g:=fun _ => 0) hs hh (by
      filter_upwards [eventually_cobounded_le_norm ‖u‖] with t h
      intro m
      simp only [norm_div,norm_pow]
      gcongr)
  rw [tsum_zero] at ht
  have hr := Complex.continuous_re.continuousAt.tendsto.comp ht
  rw [Complex.zero_re] at hr
  have h := (tendsto_const_nhds (x:=heightConstant k)).sub hr
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [A.radial_height_eq hm,A.radialHeight_exterior] with t he he'
  simp only [Function.comp_apply]
  rw [he,show A.radialHeight t = exteriorPotential A t + heightConstant k from
    sub_eq_iff_eq_add.mp he',exteriorPotential]
  ring

end HeunSpectralTrees.Operator
