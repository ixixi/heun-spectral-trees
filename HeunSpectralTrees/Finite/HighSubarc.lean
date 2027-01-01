module

public import HeunSpectralTrees.Finite.HighTransport

@[expose] public section

/-! # Differentiating on a fixed subarc, in either orientation -/

namespace HeunSpectralTrees.Finite.High.Transported

open Real MeasureTheory Set Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l} (u : Transported v)

def turnValue (s w : ℝ) := u.G s (2*π*w)
def turnRate (s w : ℝ) := evolve v u.G u.d s (2*π*w)

theorem turn_cont (s : ℝ) : Continuous (u.turnValue s) :=
  (u.cont s).comp (show Continuous (fun w : ℝ => 2*π*w) by fun_prop)

theorem subarc_forward (t : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    HasDerivAt (fun s => ∫ w in a..b, u.turnValue s w)
      (∫ w in a..b, u.turnRate t w) t := by
  let μ := volume.restrict (Ioc a b)
  let D := fun s w => slope (fun r => u.turnValue r w) t s
  have hi (s : ℝ) : Integrable (u.turnValue s) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      ((u.turn_cont s).intervalIntegrable ..)
  have hm (s : ℝ) : Integrable (D s) μ := by
    unfold D
    simp_rw [slope_def_module]
    exact ((hi s).sub (hi t)).smul _
  have hmμ : μ ≤ Velocity.turn := Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl
  have hder : ∀ᵐ w ∂μ, HasDerivAt (fun s => u.turnValue s w) (u.turnRate t w) t :=
    ae_mono hmμ (u.dt t)
  obtain ⟨L,_,hL⟩ := u.delta_bound t
  have ht : Tendsto (fun s => ∫ w, D s w ∂μ) (𝓝[≠] t)
      (𝓝 (∫ w, u.turnRate t w ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => L)
      (Eventually.of_forall fun s => (hm s).aestronglyMeasurable) ?_
      (integrable_const _) (hder.mono fun w hw => hasDerivAt_iff_tendsto_slope.mp hw)
    filter_upwards [hL.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hst
    filter_upwards [ae_mono hmμ Velocity.mem_turn] with w hw
    have hn : s ≠ t := hst
    unfold D
    rw [slope_def_module,norm_smul,norm_inv,Real.norm_eq_abs,
      inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn)),mul_comm]
    exact hs w hw
  simp_rw [intervalIntegral.integral_of_le hab]
  rw [hasDerivAt_iff_tendsto_slope]
  refine ht.congr' (Eventually.of_forall fun s => ?_)
  unfold D
  simp_rw [slope_def_module]
  rw [integral_smul,integral_sub (hi s) (hi t)]

theorem subarc (t : ℝ) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s => ∫ w in a..b, u.turnValue s w)
      (∫ w in a..b, u.turnRate t w) t := by
  rcases le_total a b with h|h
  · exact u.subarc_forward t ha.1 h hb.2
  · have hd := (u.subarc_forward t hb.1 h ha.2).neg
    simp_rw [intervalIntegral.integral_symm b a]
    exact hd

end
end HeunSpectralTrees.Finite.High.Transported
