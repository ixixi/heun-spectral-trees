module

public import HeunSpectralTrees.LowContact.StraightLift

@[expose] public section

/-! # The common constant in all straight-axis moments -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k : ℕ} {a : Arc} {r : ℝ → ℝ}

theorem straight_moments (hk : 1 < k)
    (ha : Admissible k (ratio (tips (regular k))) 1 a)
    (hc : ContinuousOn r unit) (hp : ∀ s ∈ core, 0 < r s)
    (he : ∀ s ∈ core, a.z s = (r s:ℂ)) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ n, a.value n = C * scalar (regular k) * radialMoment (regular k) 0 n := by
  obtain ⟨h₀,h₁,hi⟩ := straight_radius (by omega) ha hc hp he
  obtain ⟨C,hn,hC⟩ := straight_scalar hk ha hc hi he
  have hQ := tube_good (regular_good hk)
  refine ⟨C,hn,fun n => ?_⟩
  let p := radialArc (regular k) 0
  have hp := radial_track hk hQ 0
  have hint : IntegrableOn (p.density n) core :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hp.integrable n)
  have hint' : IntegrableOn (a.density n) core :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (ha.integrable n)
  have hv : ContinuousOn (fun s => C*p.density n s) core :=
    continuousOn_const.mul ((continuousOn_const.mul (first_cont hk)).mul
      ((hp.cont.mono Ioo_subset_Icc_self).pow n))
  have hv' : ∀ s ∈ core, ∃ d : ℝ, HasDerivAt r d s ∧ a.density n s = (d:ℂ)*(C*p.density n (r s)) := by
    intro s hs
    obtain ⟨h,h'⟩ := real_velocity he s hs (ha.deriv s hs)
    refine ⟨_,h,?_⟩
    rw [h',Arc.density,he s hs,hC s hs]
    simp only [p,Arc.density,radialArc,tip_zero,one_mul,mul_one]
    ring
  rw [mul_assoc,← radial_moment hk hQ,Arc.value,
    reparametrize hc h₀ h₁ hi (hint.const_mul C) hint' hv hv',integral_const_mul]
  rfl

end Broken
end HeunSpectralTrees.LowContact.Motion
