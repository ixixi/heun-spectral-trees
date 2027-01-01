module

public import HeunSpectralTrees.LowContact.StraightRadius
public import HeunSpectralTrees.LowRadial.JointRoot

@[expose] public section

/-! # A common choice of sheet along the distinguished radius -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k : ℕ} {a : Arc} {r : ℝ → ℝ}

theorem first_lift_ne (hk : k ≠ 0) (s : ℝ) (hs : s ∈ core) :
    (radialArc (regular k) 0).y s ≠ 0 := by
  intro e
  rcases (radial_zero hk).mp e with he|⟨j,hj⟩
  · exact hs.1.ne' he
  have h := congrArg norm hj
  rw [norm_mul,tip_norm,tip_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg hs.1.le] at h
  exact hs.2.ne h

theorem first_cont (hk : 1 < k) : ContinuousOn (radialArc (regular k) 0).y core :=
  fun s hs => ((radial_track hk (tube_good (regular_good hk)) 0).lift s hs
    (first_lift_ne (by omega) s hs)).continuousWithinAt

theorem straight_scalar (hk : 1 < k) (ha : Admissible k (ratio (tips (regular k))) 1 a)
    (hc : ContinuousOn r unit) (hi : MapsTo r core core) (he : ∀ s ∈ core, a.z s = (r s:ℂ)) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ s ∈ core, a.y s = C * (radialArc (regular k) 0).y (r s) := by
  obtain ⟨C,hC⟩ := equal_roots_on_core (k := k) (by omega) ha.lift
    ((first_cont hk).comp (hc.mono Ioo_subset_Icc_self) hi)
    (fun s hs => first_lift_ne (by omega) _ (hi hs)) (by
      intro s hs
      rw [Function.comp_apply,ha.sheet s hs,he s hs,radial_sheet (by omega)]
      simp only [radialArc,tip_zero,mul_one])
  refine ⟨C,?_,hC⟩
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr (zero_lt_one : (0:ℝ)<1)
  intro e
  exact ha.nz s hs ((hC s hs).trans (by rw [e,zero_mul]))

end Broken
end HeunSpectralTrees.LowContact.Motion
