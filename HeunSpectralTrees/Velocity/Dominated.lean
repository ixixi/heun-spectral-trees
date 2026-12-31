module
public import HeunSpectralTrees.Velocity.Regular
import Mathlib.Tactic.Positivity

/-! Differentiating an angular mean using a pointwise bound for the difference quotient. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Velocity
open MeasureTheory Filter Set Real Topology

theorem limit_mean {F : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {t L : ℝ}
    (hm : ∀ s, Integrable (F s) turn)
    (hb : ∀ᶠ s in 𝓝[≠] t, ∀ w ∈ Ioc (0:ℝ) 1, |F s w| ≤ L)
    (hd : ∀ᵐ w ∂turn, Tendsto (fun s => F s w) (𝓝[≠] t) (𝓝 (g w))) :
    Integrable g turn ∧
    Tendsto (fun s => ∫ w, F s w ∂turn) (𝓝[≠] t) (𝓝 (∫ w, g w ∂turn)) := by
  have hi : Integrable (fun _ : ℝ => L) turn := integrable_const _
  constructor
  · refine hi.mono' (aestronglyMeasurable_of_tendsto_ae (𝓝[≠] t)
      (fun s => (hm s).aestronglyMeasurable) hd) ?_
    filter_upwards [hd,mem_turn] with w hw hw'
    exact le_of_tendsto hw.norm (hb.mono (fun s hs => by rw [norm_eq_abs]; exact hs w hw'))
  · refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall
      fun s => (hm s).aestronglyMeasurable) ?_ hi hd
    filter_upwards [hb] with s hs
    filter_upwards [mem_turn] with w hw
    rw [norm_eq_abs]
    exact hs w hw

theorem qbound {u : ℝ → ℝ} {s t L : ℝ} (hne : s ≠ t)
    (h : |u s-u t| ≤ L*|s-t|) : |slope u t s| ≤ L := by
  rw [slope_def_field,abs_div]
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr h

variable {f fθ ft : ℝ → ℝ → ℝ}

theorem time_quotient (hf : Regular f fθ ft) (s t : ℝ) :
    Integrable (fun w => slope (fun u => f u (2*π*w)) t s) turn := by
  simp_rw [slope_def_field]
  exact int_angle.mp ((Continuous.intervalIntegrable ((cont hf s).sub (cont hf t)) ..).div_const _)

theorem dmean (hf : Regular f fθ ft) (t : ℝ) :
    IntervalIntegrable (fun w => ft t (2*π*w)) volume 0 1 ∧
    HasDerivAt (fun s => ∫ w in (0:ℝ)..1, f s (2*π*w))
      (∫ w in (0:ℝ)..1, ft t (2*π*w)) t := by
  obtain ⟨L,_,hL⟩ := hf.loc t
  have h := limit_mean (F := fun s w => slope (fun u => f u (2*π*w)) t s)
    (g := fun w => ft t (2*π*w)) (t := t) (L := L) (fun s => time_quotient hf s t)
  have hb : ∀ᶠ s in 𝓝[≠] t, ∀ w ∈ Ioc (0:ℝ) 1, |slope (fun u => f u (2*π*w)) t s| ≤ L := by
    filter_upwards [hL.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hst w hw
    exact qbound hst (hs w hw).2
  obtain ⟨hi,ht⟩ := h hb ((hf.ae t).mono fun _ ha => hasDerivAt_iff_tendsto_slope.mp ha.2.1)
  refine ⟨int_angle.mpr hi,?_⟩
  simp_rw [mean_turn]
  rw [hasDerivAt_iff_tendsto_slope]
  refine ht.congr' (Eventually.of_forall fun s => ?_)
  simp_rw [slope_def_field]
  rw [integral_div,integral_sub (int_angle.mp ((cont hf s).intervalIntegrable ..))
    (int_angle.mp ((cont hf t).intervalIntegrable ..))]

end HeunSpectralTrees.Velocity
