module

public import HeunSpectralTrees.Velocity.Consequences
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! # The variance of the actual transport speed, before use of the pointwise bound -/

namespace HeunSpectralTrees.Velocity
open Real Set Filter Topology Finite.High MeasureTheory
noncomputable section

variable {k : ℕ} (x : Sectors k) (e : Equiv.Perm (Fin (k+1)))

theorem strict_constant : π / √3 < C := by
  have hs : (0:ℝ) < √3 := by positivity
  rw [div_lt_iff₀ hs]
  have hc : (0 : ℝ) < C := by unfold C; norm_num
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  unfold C
  nlinarith [pi_pos,pi_lt_d4]

theorem lengths_cont (i : Fin (k+1)) : Continuous (fun t => lengths x e t i) :=
  continuous_iff_continuousAt.mpr fun t => (dlengths x e t i).continuousAt

theorem slopes_cont (i : Fin (k+1)) : Continuous (fun t => slopes x e t i) := by
  have hb : Continuous x.b := (continuous_finsetSum _ fun j _ => x.A_cont j).div_const _
  have hp : Continuous x.p := continuous_iff_continuousAt.mpr fun t => (x.dp t).continuousAt
  have hu : Continuous (x.u (e i)) :=
    continuous_iff_continuousAt.mpr fun t => (x.du (e i) t).continuousAt
  exact hb.sub ((hp.mul (x.A_cont _)).div hu fun t => (x.u_pos _ t).ne')

def onTurn (t w : ℝ) := affine (lengths x e t) (slopes x e t) (2*π*w)

theorem onTurn_cont : Continuous (Function.uncurry (onTurn x e)) := by
  have h₁ (i) : Continuous (fun p : ℝ × ℝ => lengths x e p.1 i) :=
    (lengths_cont x e i).comp continuous_fst
  have h₂ (i) : Continuous (fun p : ℝ × ℝ => slopes x e p.1 i) :=
    (slopes_cont x e i).comp continuous_fst
  unfold Function.uncurry onTurn affine cut
  exact continuous_finsetSum _ fun i _ => (h₂ i).mul
    (continuous_const.max ((h₁ i).min ((continuous_const.mul continuous_snd).sub
      (continuous_finsetSum _ fun j _ => h₁ j))))

theorem onTurn_eq (t w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) :
    velocity x e t (2*π*w) = onTurn x e t w :=
  wrap_apply (balance (lengths_pos x e t) (lengths_sum x e t) (increments_sum x e t))
    ⟨mul_nonneg turn_pos.le hw.1,mul_le_of_le_one_right turn_pos.le hw.2⟩

theorem mean_cont : Continuous (fun t => Phase.velocityMean (velocity x e t)) := by
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (onTurn_cont x e) 0 1).congr ?_
  intro t
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun w hw => (onTurn_eq x e t w hw).symm

def varianceAt (t : ℝ) :=
  ∫ w in (0:ℝ)..1, (velocity x e t (2*π*w) - Phase.velocityMean (velocity x e t))^2

theorem variance_cont : Continuous (varianceAt x e) := by
  let f := fun t w => (onTurn x e t w - Phase.velocityMean (velocity x e t))^2
  have hf : Continuous (Function.uncurry f) :=
    ((onTurn_cont x e).sub ((mean_cont x e).comp continuous_fst)).pow 2
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf 0 1).congr ?_
  intro t
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro w hw
  simp only [onTurn_eq x e t w hw,f]

end
end HeunSpectralTrees.Velocity
