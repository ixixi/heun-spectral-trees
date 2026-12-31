module
public import HeunSpectralTrees.Velocity.Energy
import Mathlib.Tactic.Positivity

/-! # Limits of the logarithmic displacement and angular area pairing -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Velocity
open MeasureTheory Filter Set Real Topology

/-- Uniform end estimates. Only boundedness is needed for the imaginary part. -/
structure LogEnd (f a g : ℝ → ℝ → ℝ) (l : Filter ℝ) (D : ℝ) : Prop where
  flim : TendstoUniformlyOn (fun t w => f t (2*π*w)) (fun _ => D) l (Icc 0 1)
  alim : TendstoUniformlyOn (fun t w => a t (2*π*w)) 0 l (Icc 0 1)
  gbdd : ∃ C ≥ (0:ℝ), ∀ᶠ t in l, ∀ w ∈ Icc (0:ℝ) 1, |g t (2*π*w)| ≤ C

variable {f a ft g : ℝ → ℝ → ℝ} {l : Filter ℝ} {D : ℝ}

theorem end_seam (h : LogEnd f a g l D) : Tendsto (fun t => f t 0) l (𝓝 D) := by
  simpa using h.flim.tendsto_at (left_mem_Icc.mpr zero_le_one)

theorem end_mean [l.IsCountablyGenerated] (hf : Regular f a ft) (h : LogEnd f a g l D) :
    Tendsto (fun t => ∫ w in (0:ℝ)..1, f t (2*π*w)) l (𝓝 D) := by
  have he := h.flim
  rw [← uIcc_of_le zero_le_one] at he
  simpa using he.tendsto_intervalIntegral_of_continuousOn (μ := volume)
    (Eventually.of_forall fun t => (cont hf t).continuousOn)

theorem end_area (h : LogEnd f a g l D) :
    Tendsto (fun t => ∫ w in (0:ℝ)..1, a t (2*π*w)*g t (2*π*w)) l (𝓝 0) := by
  obtain ⟨C,hC,hg⟩ := h.gbdd
  have h₀ : TendstoUniformlyOn (fun t w => a t (2*π*w)*g t (2*π*w)) 0 l (Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hg,Metric.tendstoUniformlyOn_iff.mp h.alim (ε/(C+1))
      (by positivity)] with t ht ha w hw
    have hv : |a t (2*π*w)| < ε/(C+1) := by simpa using ha w hw
    have hw' := mul_le_mul_of_nonneg_left ((ht w hw).trans (le_add_of_nonneg_right
      zero_le_one)) (abs_nonneg (a t (2*π*w)))
    simpa [abs_mul] using hw'.trans_lt ((lt_div_iff₀ (by positivity : 0 < C+1)).mp hv)
  rw [← uIcc_of_le zero_le_one] at h₀
  exact h₀.tendsto_intervalIntegral_nhds_zero

end HeunSpectralTrees.Velocity
