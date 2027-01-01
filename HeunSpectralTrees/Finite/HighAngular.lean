module

public import HeunSpectralTrees.Finite.HighPair

@[expose] public section

/-! # Combining the spatial and angular estimates for an adjacent pair -/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory
open scoped Real

noncomputable section

variable {k : ℕ} {x : Sectors k} {u : Levels x.mass.profile} {j l : Fin (k+1)}
    {r : Fin 6}

structure SpatialEstimate (a : Angular u j) (b : Angular u l) (g : MeanMode u)
    (hr : (constants r).HasOrder k) (p q : ℝ) (W : ℝ → ℝ) : Prop where
  measurable : AEStronglyMeasurable W volume
  nonneg : ∀ t, 0 ≤ W t
  upper : ∀ t, W t ≤ ((x.mass.profile t).datum r hr).W
  integral : Integrable (spatialTerm x.mass.profile r W)
  price : (∫ t, spatialTerm x.mass.profile r W t) ≤ Spatial.rowPrice r
  dual : ∀ t, ‖weighted (p*x.weight j t) (q*x.weight l t) (a.remainder g t) (b.remainder g t)‖ ≤
      W t*Real.sqrt (u.E t)

structure PhaseEstimate (a : Angular u j) (b : Angular u l)
    (hr : (constants r).HasOrder k) (p q : ℝ) : Prop where
  drift : ∀ t, ‖weighted (x.weightedTail j p t) (x.weightedTail l q t) (a.drift t) (b.drift t)‖ ≤
      (x.mass.profile t).R*π*(x.mass.profile t).p*(x.mass.profile t).u*
      (1-(x.mass.profile t).u)*((x.mass.profile t).datum r hr).U
  wave : ∀ t, ‖weighted (x.weightedTail j p t) (x.weightedTail l q t) (a.omega t) (b.omega t)‖ ≤
      (x.mass.profile t).R*((x.mass.profile t).datum r hr).V

theorem Angular.close (a : Angular u j) (b : Angular u l) (g : MeanMode u)
    (hr : (constants r).HasOrder k) (hv : Verified r (constants r).initial)
    (ha : a.predicted = (nominal x.hk).plus) (hb : b.predicted = (nominal x.hk).minus)
    (hphase : ∀ p q : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → PhaseEstimate a b hr p q)
    (hspatial : ∀ p q : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      ∃ W, SpatialEstimate a b g hr p q W) :
    (nominal x.hk).Close a.observed b.observed := by
  intro p q hp hp' hq hq'
  obtain ⟨W,hw⟩ := hspatial p q hp hp' hq hq'
  have hφ := hphase p q hp hp' hq hq'
  have hi := (u.reduce x.mass.dynamics x.mass.ends hr hv hw.measurable hw.nonneg hw.upper
    hw.integral).1
  have hgap := u.gap x.mass.dynamics x.mass.ends hr hv hw.measurable hw.nonneg hw.upper
    hw.integral hw.price
  rw [← ha,← hb,goal_eq]
  refine lt_of_le_of_lt (a.error_by_response b g p q hi ?_) hgap
  exact fun t => a.response_le b g hr hp hp' hq hq' t (hw.dual t) (hφ.drift t) (hφ.wave t)

end
end HeunSpectralTrees.Finite.High
