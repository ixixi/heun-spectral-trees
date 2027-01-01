module

public import HeunSpectralTrees.Finite.HighJoinedAnalytic
public import HeunSpectralTrees.Finite.HighHalfPair
public import HeunSpectralTrees.Finite.HighFixedEnds
public import HeunSpectralTrees.Finite.HighRay

@[expose] public section

/-! # From the physical half-sector charts to the ray integrals -/

namespace HeunSpectralTrees.Finite.High

open Real Set Filter Topology Velocity

noncomputable section

variable {k : ℕ} {r : Radii k} {Γ : Fin (k+1) → ℝ → ℂ} {t : ℂ}
open scoped ComplexConjugate

structure Developing (r : Radii k) (Γ : Fin (k+1) → ℝ → ℂ) (t : ℂ) where
  A : Fin (k+1) → ℂ → ℂ
  B : Fin (k+1) → ℂ → ℂ
  charts : ∀ i, Strip.Pair k (r.r i) (A i) (B i)
  avoid : ∀ i, ∀ w ∈ Strip.land k (r.r i), A i w ≠ t ∧ B i (conj w) ≠ t
  lower : ∀ i, ∀ s : ℝ, 0 < s → A i s = Γ i s
  upper : ∀ i, ∀ s : ℝ, 0 < s → B i s = Γ (i+1) s

namespace Developing

variable (d : Developing r Γ t)

def F (i : Fin (k+1)) :=
  Strip.joined k (r.r i) (Strip.inverseAt t (d.A i)) (Strip.inverseAt t (d.B i))

theorem halves (i : Fin (k+1)) : Strip.Halves k (r.r i)
    (Strip.inverseAt t (d.A i)) (Strip.inverseAt t (d.B i)) :=
  (d.charts i).reciprocal (by have := r.hk; omega) (r.hr i) (d.avoid i)

theorem analytic : AnalyticStrips d.F := by
  intro i χ φ hφ
  apply (d.halves i).analytic (by have := r.hk; omega) (r.hr i)
  simpa [Strip.full]

theorem nonzero (i : Fin (k+1)) (χ : ℝ) (φ : ℝ) (hφ : φ ∈ Icc (0:ℝ) (2*π/k)) :
    d.F i (χ + Complex.I*φ) ≠ 0 := by
  apply (d.halves i).joined_ne (by have := r.hk; omega) (r.hr i)
  simpa [Strip.full]

theorem starts (i : Fin (k+1)) (s : ℝ) (hs : 0 < s) :
    r.pullback d.F i s 0 = 1/(Γ i s-t) := by
  rw [Radii.pullback,F,Complex.ofReal_zero,mul_zero,add_zero,Strip.joined_zero,
    Radii.coordinate,Strip.length_chi,exp_log hs,Strip.inverseAt,d.lower i s hs]

theorem finishes (i : Fin (k+1)) (s : ℝ) (hs : 0 < s) :
    r.pullback d.F i s (2*π/k) = 1/(Γ (i+1) s-t) := by
  rw [Radii.pullback,F,Strip.joined_end r.hk0 (by simp)]
  simp only [Complex.add_re,Complex.I_mul_re,Complex.ofReal_re,Complex.ofReal_im,
    neg_zero,add_zero,Radii.coordinate,Strip.length_chi,exp_log hs,Strip.inverseAt,d.upper i s hs]

theorem matching : Matched (r.pullback d.F) :=
  fun i s hs => (d.finishes i s hs).trans (d.starts (i+1) s hs).symm

theorem moments : stripSeams r d.F = fun i => Selection.rayMoment (Γ i) t :=
  stripSeams_eq_moments d.starts

def Ends (a : ℂ) : Prop :=
  (∀ i, ModelEnd r.sectors.clock (fun _ => 1/((k:ℝ)+1))
      (r.pullback d.F) (order i) (frames k a i) atBot 1) ∧
  ∀ i, ∃ c ≠ 0, ModelEnd r.sectors.clock
      (fun j => r.r j/r.sectors.radiusSum) (r.pullback d.F) (order i) (frames k a i) atTop c

theorem atlas {a : ℂ} (ha : a ≠ 0) (he : d.Ends a) : Atlas r d.F a :=
  r.atlas ha d.analytic d.nonzero d.matching he.1 he.2

theorem strict {q : Fin 6} (hq : (constants q).HasOrder k)
    (hv : Verified q (constants q).initial) {a : ℂ} (ha : a ≠ 0) (he : d.Ends a) :
    StrictPolygon (fun i => Selection.rayMoment (Γ i) t) :=
  strict_moments_of_atlas hq hv (d.atlas ha he) d.starts

end Developing

end
end HeunSpectralTrees.Finite.High
