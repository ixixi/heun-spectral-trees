module

public import HeunSpectralTrees.Finite.HighDecay
public import HeunSpectralTrees.Finite.HighSector

@[expose] public section

/-! # Mass normalization from the sector differential equations -/

namespace HeunSpectralTrees.Finite.High.Sectors

open MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ} (x : Sectors k)

def raw (t : ℝ) := x.s t * Real.exp (-t)
def M₀ := ∫ t, x.p t*x.raw t
def factor := ((k:ℝ)+1)/x.M₀
def H (t : ℝ) := x.factor*x.raw t

theorem raw_pos (t : ℝ) : 0 < x.raw t := mul_pos (x.hs t) (Real.exp_pos _)

theorem draw (t : ℝ) : HasDerivAt x.raw ((x.p t-1)*x.raw t) t := by
  have hd : HasDerivAt x.s (x.s t*x.p t) t := x.ds t
  convert hd.fun_mul (hasDerivAt_id' t).neg.exp using 1
  · rfl
  · simp only [raw,Pi.neg_apply]
    ring

theorem decay : Tendsto x.raw atBot (𝓝 0) ∧ Tendsto x.raw atTop (𝓝 0) ∧ Integrable x.raw := by
  have hp : 0 < P k-1 := by
    rw [P,sub_pos,lt_div_iff₀ x.hkR]
    linarith
  exact decay_both (w := fun t => x.p t-1) hp (by norm_num : (0:ℝ)-1 < 0)
    (x.p_bot.sub_const 1) (x.p_top.sub_const 1) x.raw_pos x.draw

theorem raw_mass_cont : Continuous (fun t => x.p t*x.raw t) :=
  continuous_iff_continuousAt.mpr fun t => (x.dp t).continuousAt.mul (x.draw t).continuousAt

theorem raw_mass_int : Integrable (fun t => x.p t*x.raw t) := by
  refine (x.decay.2.2.const_mul (P k)).mono' x.raw_mass_cont.aestronglyMeasurable ?_
  refine ae_of_all _ fun t => ?_
  rw [Real.norm_of_nonneg (mul_pos (x.hp t) (x.raw_pos t)).le]
  exact mul_le_mul_of_nonneg_right (x.p_le t) (x.raw_pos t).le

theorem M₀_pos : 0 < x.M₀ :=
  integral_pos_of_integrable_nonneg_nonzero x.raw_mass_cont x.raw_mass_int
    (fun t => (mul_pos (x.hp t) (x.raw_pos t)).le) (mul_pos (x.hp 0) (x.raw_pos 0)).ne'

theorem factor_pos : 0 < x.factor := div_pos (by positivity) x.M₀_pos

theorem H_pos (t : ℝ) : 0 < x.H t := mul_pos x.factor_pos (x.raw_pos t)

theorem dH (t : ℝ) : HasDerivAt x.H (-(1-x.p t)*x.H t) t := by
  convert (x.draw t).const_mul x.factor using 1
  · rfl
  · unfold H
    ring

theorem total_mass : (∫ t, x.p t*x.H t) = (k:ℝ)+1 := by
  have he : (fun t => x.p t*x.H t) = fun t => x.factor*(x.p t*x.raw t) := by
    funext t
    unfold H
    ring
  rw [he,integral_const_mul]
  exact div_mul_cancel₀ _ x.M₀_pos.ne'

theorem H_bot : Tendsto x.H atBot (𝓝 0) := by
  unfold H
  simpa using x.decay.1.const_mul x.factor

theorem H_top : Tendsto x.H atTop (𝓝 0) := by
  unfold H
  simpa using x.decay.2.1.const_mul x.factor

def mass : Mass k :=
  ⟨x.p,x.b,x.H,x.hk,x.hb,x.b_lt_p,x.p_le,x.H_pos,x.antitone_b,x.dp,x.dH,
    x.total_mass,x.p_bot,x.H_bot,x.p_top,x.H_top⟩

theorem normalized :
    (∫ t, x.mass.h t) = (k:ℝ)+1 ∧ (∫ t, x.H t) = (k:ℝ)+1 ∧
      (∫ t, (x.mass.profile t).F) = 1 :=
  ⟨x.total_mass,x.mass.integral_H.2,x.mass.integral_F.2⟩

end
end HeunSpectralTrees.Finite.High.Sectors
