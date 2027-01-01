module

public import HeunSpectralTrees.Velocity.Variance
public import HeunSpectralTrees.Finite.HighFlow
public import HeunSpectralTrees.Finite.HighTrace
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! # The deviation and variance of the velocity trace -/

namespace HeunSpectralTrees.Velocity

open Finite.High Real

theorem bounds {k : ℕ} {j l : Fin (k+1)} (x : Sectors k) (v : Trace x j l) (t : ℝ) :
    (∀ θ, |v.v t θ - Phase.velocityMean (v.v t)| ≤ π*(x.p t-x.b t)*(1-(x.mass.profile t).u)) ∧
    ((∫ w in (0:ℝ)..1, (v.v t (2*π*w)-Phase.velocityMean (v.v t))^2) ≤
      (x.mass.profile t).sigma^2) := by
  let s := x.mass.profile t
  constructor
  · intro θ
    rw [abs_sub_comm]
    exact Phase.velocity_bound (v.transport t) s.hb s.hbp θ
  · refine (velocity_variance (v.transport t) s.hb s.hbp).trans ?_
    change (π*(s.p-s.b)*(1-s.u))^2/3 ≤ (C*s.p*s.u*(1-s.u))^2
    have he : s.p*s.u = s.p-s.b := mul_div_cancel₀ _ s.hp.ne'
    have hc : π^2/3 ≤ C^2 := by
      unfold C
      nlinarith [pi_pos,pi_lt_d4]
    rw [mul_assoc C s.p s.u,he]
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg ((s.p-s.b)*(1-s.u)))]

end HeunSpectralTrees.Velocity
