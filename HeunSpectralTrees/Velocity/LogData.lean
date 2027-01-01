module

public import HeunSpectralTrees.Velocity.LogEnd
public import HeunSpectralTrees.Velocity.Mixed
public import HeunSpectralTrees.Velocity.Trace
public import HeunSpectralTrees.Finite.HighLevels

@[expose] public section

/-! # Logarithmic displacement on a cylinder with a moving velocity field -/

namespace HeunSpectralTrees.Velocity
open MeasureTheory Filter Set Real Topology Finite.High

noncomputable section

/-- Local transport and the two asymptotic estimates for log z − x − iΘ. -/
structure LogBand (v : ℝ → ℝ → ℝ) where
  f : ℝ → ℝ → ℝ
  a : ℝ → ℝ → ℝ
  ft : ℝ → ℝ → ℝ
  g : ℝ → ℝ → ℝ
  b : ℝ → ℝ → ℝ
  gt : ℝ → ℝ → ℝ
  D : ℝ
  hf : Regular f a ft
  hg : Regular g b gt
  he : ∀ t, equations ft gt a b v t
  bot : LogEnd f a g atBot 0
  top : LogEnd f a g atTop D

variable {k : ℕ} {j l : Fin (k+1)} (x : Sectors k)

def logData (v : Trace x j l) (h : LogBand v.v) : LogData x.mass.profile where
  U t := ∫ w in (0:ℝ)..1, h.f t (2*π*w)
  V t := ∫ w in (0:ℝ)..1, h.a t (2*π*w)*h.g t (2*π*w)
  H := energy h.a h.b
  M := cross v.v h.a
  D := h.D
  dU t := displacement_mean h.hf h.hg (v.transport t).cont (h.he t)
  dV t := displacement_area h.hf h.hg (v.transport t).cont (h.he t)
  Ub := end_mean h.hf h.bot
  Ut := end_mean h.hf h.top
  Vb := end_area h.bot
  Vt := end_area h.top
  H_nonneg := energy_nonneg _ _
  mixed t := (mixed h.hf h.hg (v.transport t).cont (Phase.velocityMean (v.v t))).trans
    (add_le_add le_rfl (bounds x v t).2)

theorem displacement_bound (l : Fin (k+1)) (h : LogBand (velocity x (order l))) :
    h.D ≤ C^2*(∫ t, logDensity x.mass.profile t) :=
  (logData x (trace x l) h).upper x.mass.dynamics x.mass.ends

end
end HeunSpectralTrees.Velocity
