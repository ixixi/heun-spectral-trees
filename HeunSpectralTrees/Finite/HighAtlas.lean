module

public import HeunSpectralTrees.Finite.HighGluing
public import HeunSpectralTrees.Finite.HighAngularLimit

@[expose] public section

/-! # The high-order theorem for the developing strips -/

namespace HeunSpectralTrees.Finite.High

open Velocity Real Set Filter Topology

noncomputable section

variable {k : ℕ}

structure Atlas (r : Radii k) (F : Fin (k+1) → ℂ → ℂ) (a : ℂ) : Prop where
  scale : a ≠ 0
  analytic : AnalyticStrips F
  nonzero : ∀ i χ, ∀ φ ∈ Icc (0:ℝ) (2*π/k), F i ((χ:ℝ)+Complex.I*φ) ≠ 0
  matched : Matched (r.pullback F)
  apex : ∀ i, StripLimit r.sectors.clock (r.pullback F) (order i) (frames k a i) atBot 1
  cylinder : ∀ i, ∃ c ≠ 0,
    StripLimit r.sectors.clock (r.pullback F) (order i) (frames k a i) atTop c

theorem Atlas.data {r : Radii k} {F : Fin (k+1) → ℂ → ℂ} {a : ℂ} (h : Atlas r F a) :
    StripData r.sectors.clock a (r.pullback F) := by
  refine ⟨h.scale,fun i s _ φ hp => h.nonzero i (r.coordinate i s) φ hp,
    h.analytic.cauchy r,h.matched,?_⟩
  intro i
  obtain ⟨G,hG⟩ := r.sector_map h.analytic h.matched i (frames k a i)
  obtain ⟨c,hc,h'⟩ := h.cylinder i
  exact ⟨G,c,hc,hG,hG.limit (h.analytic.cauchy r) (h.apex i),hG.limit (h.analytic.cauchy r) h'⟩

def stripSeams (r : Radii k) (F : Fin (k+1) → ℂ → ℂ) :=
  seamIntegral (seamValues (r.pullback F))

theorem high_of_atlas {q : Fin 6} (hq : (constants q).HasOrder k)
    (hv : Verified q (constants q).initial)
    {r : Radii k} {F : Fin (k+1) → ℂ → ℂ} {a : ℂ} {I : Fin (k+1) → ℂ}
    (h : Atlas r F a)
    (hs : ∀ j, stripSeams r F (j+1)-stripSeams r F j =
      -2*Complex.I*(↑(sin (π/k)) : ℂ)*I j) :
    Clockwise I ∧ (∀ j, 1/100/((k:ℝ)+1) < turns I j) ∧
      (∑ i, turns I i = 2*π) ∧ StrictPolygon (stripSeams r F) :=
  high_of_charts hq hv hs h.scale h.data.charts

end
end HeunSpectralTrees.Finite.High
