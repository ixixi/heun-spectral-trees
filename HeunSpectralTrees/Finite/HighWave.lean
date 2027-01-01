module

public import HeunSpectralTrees.Finite.HighOrigin
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! # The two moving modes as a single boundary correction

The convolution and the terminal mass enter with opposite signs.
This gives the weighted identity by differentiating one expression.
-/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {u : Levels x.mass.profile} {j : Fin (k+1)}

structure MeanMode (u : Levels x.mass.profile) where
  g : ℝ → ℂ
  f : ℝ → ℂ
  dg : ∀ t, HasDerivAt g (g t+f t) t
  bot : Tendsto g atBot (𝓝 0)
  top : Tendsto g atTop (𝓝 0)
  bound : ∀ t, ‖f t‖ ≤ (x.mass.profile t).sigma*Real.sqrt (8/13*u.A t+64/39*u.E t)

structure Angular (u : Levels x.mass.profile) (j : Fin (k+1)) where
  avg : ℝ → ℂ
  omega : ℝ → ℂ
  drift : ℝ → ℂ
  initial : ℂ
  final : ℂ
  bot : Tendsto omega atBot (𝓝 initial)
  top : Tendsto omega atTop (𝓝 final)
  dω : ∀ t, HasDerivAt omega (Complex.I*((u.v₀ t:ℂ)*omega t-drift t)) t
  integrable : Integrable (fun t => (x.weight j t:ℂ)*avg t)

namespace Angular

variable (a : Angular u j) (g : MeanMode u)

def swept (t : ℝ) := u.m t*a.omega t

def velocity (t : ℝ) := -Complex.I*u.m t*a.drift t + u.res t*a.omega t

def remainder (t : ℝ) := a.avg t-g.g t-a.swept t

def charge (t : ℝ) := (x.weight j t:ℂ)*a.avg t

def observed := ∫ t, a.charge t

def predicted := (↑((k:ℝ)+1):ℂ)*a.initial

def balance (t : ℝ) := (x.tail j t:ℂ)*a.swept t - (x.convolution j t:ℂ)*g.g t

def response (t : ℝ) :=
  (x.weight j t:ℂ)*a.remainder g t + (x.tail j t:ℂ)*a.velocity t -
  (x.convolution j t:ℂ)*g.f t

theorem dswept (t : ℝ) : HasDerivAt a.swept (a.velocity t) t := by
  convert (u.dm t).fun_mul (a.dω t) using 1
  · rfl
  unfold velocity
  ring

theorem dbalance (t : ℝ) : HasDerivAt (a.balance g) (a.response g t-a.charge t) t := by
  have ht := (Phase.dtail x j t).ofReal_comp
  have hc := (x.dconvolution j t).ofReal_comp
  convert (ht.fun_mul (a.dswept t)).fun_sub (hc.fun_mul (g.dg t)) using 1
  · rfl
  unfold response charge remainder
  push_cast
  ring

theorem balance_bot : Tendsto (a.balance g) atBot (𝓝 a.predicted) := by
  unfold balance swept predicted
  simpa using ((x.tail_bot j).ofReal.mul (u.mb.mul a.bot)).sub
    ((x.convolution_bot j).ofReal.mul g.bot)

theorem balance_top : Tendsto (a.balance g) atTop (𝓝 0) := by
  unfold balance swept
  simpa using ((x.tail_top j).ofReal.mul (u.mt.mul a.top)).sub
    ((x.convolution_top j).ofReal.mul g.top)

end Angular
end
end HeunSpectralTrees.Finite.High
