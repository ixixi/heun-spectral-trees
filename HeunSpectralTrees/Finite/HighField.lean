module

public import HeunSpectralTrees.Finite.HighTrace
public import HeunSpectralTrees.Finite.HighMoving
public import HeunSpectralTrees.Finite.HighAngular

@[expose] public section

/-! # Applying the phase estimates to the angular means at a chosen seam -/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory Set
open scoped Real

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {r : Fin 6}

structure SectorField (v : Trace x j l) where
  G : ℝ → ℝ → ℂ
  M : ℝ
  continuous : Continuous (Function.uncurry G)
  bound : ∀ t y, ‖G t y‖ ≤ M
  levels : Levels x.mass.profile
  mean : ∀ t, levels.v₀ t = Phase.velocityMean (v.v t)

namespace SectorField

variable {v : Trace x j l} (f : SectorField v)

def right : Angular f.levels j :=
  sectorMean f.levels j (x.dwidth j) (x.width_bot j) (x.width_top j)
    f.continuous f.bound (v.plus ·)

def left : Angular f.levels l :=
  sectorMean f.levels l (a := fun t => -Phase.width x l t) (fun t => by
    convert (x.dwidth l t).neg using 1
    ring) (x.width_bot l).neg (x.width_top l).neg f.continuous f.bound (v.minus ·)

theorem right_apex : f.right.predicted = (nominal x.hk).plus := apex_plus x.hk

theorem left_apex : f.left.predicted = (nominal x.hk).minus := apex_minus x.hk

theorem drift_r (t : ℝ) : f.right.drift t = Phase.drift (v.v t) (Phase.width x j t) := by
  change drift _ (f.levels.v₀ t) _ = _
  rw [f.mean]
  rfl

theorem drift_l (t : ℝ) : f.left.drift t = Phase.drift (v.v t) (-Phase.width x l t) := by
  change drift _ (f.levels.v₀ t) _ = _
  rw [f.mean]
  rfl

theorem phase (hj : j ≠ l) (hr : (constants r).HasOrder k) (p q : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    PhaseEstimate f.right f.left hr p q := by
  constructor
  · intro t
    rw [f.drift_r,f.drift_l]
    exact Phase.profile_U x j l t hj r hr ⟨hp,hp'⟩ ⟨hq,hq'⟩
      (v.transport t) (v.linear_plus t) (v.linear_minus t)
  · intro t
    exact Phase.actual_V x j l t r hr ⟨hp,hp'⟩ ⟨hq,hq'⟩

theorem close (hj : j ≠ l) (hr : (constants r).HasOrder k)
    (hv : Verified r (constants r).initial) (g : MeanMode f.levels)
    (hs : ∀ p q : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      ∃ W, SpatialEstimate f.right f.left g hr p q W) :
    (nominal x.hk).Close f.right.observed f.left.observed :=
  f.right.close f.left g hr hv f.right_apex f.left_apex (f.phase hj hr) hs

end SectorField
end
end HeunSpectralTrees.Finite.High
