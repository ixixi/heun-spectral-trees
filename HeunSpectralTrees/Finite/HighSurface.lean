module

public import HeunSpectralTrees.Finite.HighModeEnds
public import HeunSpectralTrees.Finite.HighFourier
public import HeunSpectralTrees.Velocity.LogData

@[expose] public section

/-! # The energy, transport and Fourier estimates on a normalized band -/

namespace HeunSpectralTrees.Finite.High

open Real Set MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)}

structure SurfaceBand (v : Trace x j l) where
  field : Transported v
  c : ℂ
  bot : field.End atBot 1
  top : field.End atTop c
  log : Velocity.LogBand v.v
  modulus : ∀ t y, ‖field.G t y‖ = exp (-(log.f t y))

namespace SurfaceBand

variable {v : Trace x j l} (s : SurfaceBand v)

theorem terminal : ‖s.c‖ = exp (-s.log.D) := by
  have ht := s.top.seam.norm
  have he := (Velocity.end_seam s.log.top).neg.rexp
  exact tendsto_nhds_unique ht (he.congr' (Eventually.of_forall fun t => (s.modulus t 0).symm))

theorem terminal_sq : ‖s.c‖^2 = exp (-2*s.log.D) := by
  rw [s.terminal,sq,← exp_add]
  congr 1
  ring

theorem terminal_ne : s.c ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [s.terminal]; exact (exp_pos _).ne')

def levels : Levels x.mass.profile where
  log := Velocity.logData x v s.log
  A := s.field.A
  E := s.field.E
  m := s.field.mode 1
  v₀ t := Phase.velocityMean (v.v t)
  res := s.field.residual
  mEnd := s.c
  E_nonneg t := (s.field.slice t).nonneg
  dA := s.field.dA
  Ab := by simpa using s.bot.signed_limit
  At := by
    change Tendsto _ _ (𝓝 (exp (-2*s.log.D)))
    rw [← s.terminal_sq]
    exact s.top.signed_limit
  mb := s.bot.first
  mt := s.top.first
  m_sq t := Modes.mode_sq (s.field.slice t).area_sum (s.field.slice t).energy_sum
  dm := s.field.dfirst
  res_le t := (s.field.slice t).first_bound v t

def meanMode : MeanMode s.levels where
  g := s.field.mode 0
  f := s.field.interaction 0
  dg := s.field.dmean
  bot := s.bot.mean
  top := s.top.mean
  bound t := (s.field.slice t).mean_bound v t

def sector : SectorField v where
  G := s.field.G
  M := s.field.M
  continuous := s.field.continuous
  bound := s.field.bounded
  levels := s.levels
  mean _ := rfl

def expansion : Expansion s.sector s.meanMode where
  c t := Spatial.Circle.coeff (s.field.G t)
  zero _ := rfl
  first _ := rfl
  energy t := (s.field.slice t).energy_sum
  series t := (s.field.slice t).angular_series

theorem close {r : Fin 6} (hj : j ≠ l) (hr : (constants r).HasOrder k)
    (hv : Verified r (constants r).initial) :
    (nominal x.hk).Close s.sector.right.observed s.sector.left.observed :=
  s.sector.fourier_close s.meanMode s.expansion hj hr hv

end SurfaceBand
end
end HeunSpectralTrees.Finite.High
