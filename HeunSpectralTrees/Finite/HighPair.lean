module

public import HeunSpectralTrees.Finite.HighResponse
public import HeunSpectralTrees.Finite.HighPhaseBounds

@[expose] public section

/-! # Pointwise estimate for a pair of sectors -/

namespace HeunSpectralTrees.Finite.High.Angular

open MeasureTheory
open scoped Real

variable {k : ℕ} {x : Sectors k} {u : Levels x.mass.profile} {j l : Fin (k+1)}
  (a : Angular u j) (b : Angular u l) (g : MeanMode u) {p q : ℝ}
  {r : Fin 6} (hr : (constants r).HasOrder k)

theorem response_eq (p q t : ℝ) :
    weighted p q (a.response g t) (b.response g t) =
    weighted (p*x.weight j t) (q*x.weight l t) (a.remainder g t) (b.remainder g t) +
    (-Complex.I*u.m t*weighted (x.weightedTail j p t) (x.weightedTail l q t)
      (a.drift t) (b.drift t) +
      u.res t*weighted (x.weightedTail j p t) (x.weightedTail l q t) (a.omega t) (b.omega t)) -
    (↑(p*x.convolution j t-q*x.convolution l t):ℂ)*g.f t := by
  unfold response velocity weighted Sectors.weightedTail
  push_cast
  ring

theorem response_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (t : ℝ) {W : ℝ → ℝ}
    (hS : ‖weighted (p*x.weight j t) (q*x.weight l t) (a.remainder g t) (b.remainder g t)‖ ≤
      W t*Real.sqrt (u.E t))
    (hU : ‖weighted (x.weightedTail j p t) (x.weightedTail l q t) (a.drift t) (b.drift t)‖ ≤
      (x.mass.profile t).R*π*(x.mass.profile t).p*(x.mass.profile t).u*
      (1-(x.mass.profile t).u)*((x.mass.profile t).datum r hr).U)
    (hV : ‖weighted (x.weightedTail j p t) (x.weightedTail l q t) (a.omega t) (b.omega t)‖ ≤
      (x.mass.profile t).R*((x.mass.profile t).datum r hr).V) :
    ‖weighted p q (a.response g t) (b.response g t)‖ ≤ basic x.mass.profile r hr u.A u.E W t := by
  have h₁ := velocity_bound u t hr hU hV
  have h₂ := mean_bound (x.mass.profile t) hr (x.convolution_mix j l hp hp' hq hq' t) (g.bound t)
  have h₃ := (((x.mass.profile t).datum r hr).root_control (u.area_pos t).le (u.E_nonneg t))
  rw [response_eq]
  refine (norm_sub_le _ _).trans (le_trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hS h₁)) h₂) ?_)
  unfold basic size
  linarith only [mul_le_mul_of_nonneg_left h₃ (x.mass.profile t).hF.le]

end HeunSpectralTrees.Finite.High.Angular
