module

public import HeunSpectralTrees.Finite.HighTransport

@[expose] public section

/-! # Differentiating time-dependent complex angular integrals -/

namespace HeunSpectralTrees.Finite.High

open Real MeasureTheory Set Filter Topology

noncomputable section

theorem complex_dmean (F : ℝ → ℝ → ℂ) (g : ℝ → ℂ) (t L : ℝ)
    (hint : ∀ s, IntervalIntegrable (F s) volume 0 1)
    (hL : ∀ᶠ s in 𝓝 t, ∀ w ∈ Ioc (0:ℝ) 1, ‖F s w-F t w‖ ≤ L*|s-t|)
    (hder : ∀ᵐ w ∂Velocity.turn, HasDerivAt (fun s => F s w) (g w) t) :
    HasDerivAt (fun s => ∫ w in (0:ℝ)..1, F s w) (∫ w in (0:ℝ)..1, g w) t := by
  let D := fun s w => slope (fun u => F u w) t s
  have hi (s : ℝ) : Integrable (F s) Velocity.turn :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hint s)
  have hm (s : ℝ) : Integrable (D s) Velocity.turn := by
    unfold D
    simp_rw [slope_def_module]
    exact ((hi s).sub (hi t)).smul _
  have ht : Tendsto (fun s => ∫ w, D s w ∂Velocity.turn) (𝓝[≠] t)
      (𝓝 (∫ w, g w ∂Velocity.turn)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => L)
      (Eventually.of_forall fun s => (hm s).aestronglyMeasurable) ?_
      (integrable_const _) ((hder).mono fun w hw => hasDerivAt_iff_tendsto_slope.mp hw)
    filter_upwards [hL.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hst
    filter_upwards [Velocity.mem_turn] with w hw
    have hn : s ≠ t := hst
    unfold D
    rw [slope_def_module,norm_smul,norm_inv,Real.norm_eq_abs]
    rw [inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn)),mul_comm]
    exact hs w hw
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  rw [hasDerivAt_iff_tendsto_slope]
  refine ht.congr' (Eventually.of_forall fun s => ?_)
  unfold D
  simp_rw [slope_def_module]
  rw [integral_smul, integral_sub (hi s) (hi t)]

def phaseFactor (n : ℤ) (y : ℝ) := Complex.exp (Complex.I*(n:ℂ)*(y:ℂ))

theorem phaseFactor_norm (n : ℤ) (y : ℝ) : ‖phaseFactor n y‖ = 1 := by
  have h : Complex.I*(n:ℂ)*(y:ℂ) = (((n:ℝ)*y:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [phaseFactor,h,Complex.norm_exp_ofReal_mul_I]

theorem phaseFactor_cont (n : ℤ) : Continuous (phaseFactor n) := by
  unfold phaseFactor
  fun_prop

namespace Transported

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l} (u : Transported v)

theorem dcoeff (t : ℝ) (n : ℤ) :
    HasDerivAt (fun s => Spatial.Circle.coeff (u.G s) n)
      (Spatial.Circle.coeff (evolve v u.G u.d t) n) t := by
  obtain ⟨L,_,hl⟩ := u.delta_bound t
  refine complex_dmean (fun s w => u.G s (2*π*w)*phaseFactor n (2*π*w))
    (fun w => evolve v u.G u.d t (2*π*w)*phaseFactor n (2*π*w)) t L ?_ ?_ ?_
  · intro s
    have hc : Continuous (fun w : ℝ => 2*π*w) := by fun_prop
    exact (((u.cont s).comp hc).mul ((phaseFactor_cont n).comp hc)).intervalIntegrable ..
  · filter_upwards [hl] with s hs w hw
    rw [← sub_mul,norm_mul,phaseFactor_norm,mul_one]
    exact hs w hw
  · exact (u.dt t).mono fun w hw => hw.mul_const _

end Transported
end
end HeunSpectralTrees.Finite.High
