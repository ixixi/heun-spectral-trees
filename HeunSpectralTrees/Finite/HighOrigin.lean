module

public import HeunSpectralTrees.Finite.HighFromLevels
public import HeunSpectralTrees.Phase.ActualMass

@[expose] public section

/-! # Boundary values and derivatives of the two auxiliary weights -/

namespace HeunSpectralTrees.Finite.High.Sectors

open MeasureTheory Filter Topology Set

noncomputable section

variable {k : ℕ} (x : Sectors k) (j : Fin (k+1))

theorem tail_top : Tendsto (x.tail j) atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id

theorem tail_bot : Tendsto (x.tail j) atBot (𝓝 ((k:ℝ)+1)) := by
  rw [← x.weight_mass j]
  exact (aecover_Ioi tendsto_id).integral_tendsto_of_countably_generated (x.weight_int j)

theorem convolution_pos (t : ℝ) : 0 < x.convolution j t := by
  rw [x.convolution_eq]
  exact div_pos (mul_pos (x.H_pos t) (x.u_pos j t)) (x.m_pos j)

theorem convolution_top : Tendsto (x.convolution j) atTop (𝓝 0) := by
  have he : x.convolution j = fun t => x.H t*x.u j t/x.m j := funext (x.convolution_eq j)
  rw [he]
  simpa using (x.H_top.mul (x.u_top j)).div_const (x.m j)

theorem convolution_bot : Tendsto (x.convolution j) atBot (𝓝 0) := by
  have he : x.convolution j = fun t => x.H t*x.u j t/x.m j := funext (x.convolution_eq j)
  rw [he]
  simpa using (x.H_bot.mul (x.u_bot j)).div_const (x.m j)

theorem dconvolution (t : ℝ) :
    HasDerivAt (x.convolution j) (x.weight j t-x.convolution j t) t := by
  have hd := ((x.dH t).fun_mul (x.du j t)).div_const (x.m j)
  have he : x.convolution j = fun t => x.H t*x.u j t/x.m j := funext (x.convolution_eq j)
  rw [he]
  convert hd using 1
  change x.p t*x.H t*x.A j t/x.m j-x.H t*x.u j t/x.m j = _
  ring

theorem convolution_mix (l : Fin (k+1)) {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (t : ℝ) :
    |p*x.convolution j t-q*x.convolution l t| ≤ (x.mass.profile t).D := by
  have hj := x.convolution_pos j t
  have hl := x.convolution_pos l t
  have h₁ := (mul_le_of_le_one_left hj.le hp').trans (x.convolution_bound j t)
  have h₂ := (mul_le_of_le_one_left hl.le hq').trans (x.convolution_bound l t)
  exact abs_le.mpr ⟨by linarith only [h₂,mul_nonneg hp hj.le],
    by linarith only [h₁,mul_nonneg hq hl.le]⟩

end
end HeunSpectralTrees.Finite.High.Sectors
