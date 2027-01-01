module

public import HeunSpectralTrees.Finite.HighDeveloping
public import HeunSpectralTrees.Finite.HighChartEnds

@[expose] public section

/-! # The logarithmic derivative on each open half-strip -/

namespace HeunSpectralTrees.Finite.High

open Complex Filter Set Topology Strip
open scoped Real ComplexConjugate

noncomputable section

variable {k : ℕ} {r : Radii k} {Γ : Fin (k+1) → ℝ → ℂ} {z : ℂ}

theorem reciprocal_quotient {A u F : ℂ → ℂ} {v : ℂ}
    (hu : HasDerivAt u v z) (ha : DifferentiableAt ℂ A (u z)) (hn : A (u z) ≠ 0)
    (he : ∀ᶠ w in 𝓝 z, F w = inverseAt 0 A (u w)) :
    -quotient F z = v * quotient A (u z) := by
  have h : F =ᶠ[𝓝 z] (fun w => (A (u w))⁻¹) := by
    simpa only [EventuallyEq,inverseAt,sub_zero,one_div] using! he
  have hd := (((ha.hasDerivAt.comp z hu).inv hn).congr_of_eventuallyEq h).deriv
  rw [quotient,quotient,hd,h.self_of_nhds,Function.comp_apply]
  field_simp

namespace Developing

variable (d : Developing r Γ 0) (i : Fin (k+1))

theorem left_rate (hz : z ∈ slit k) :
    -quotient (d.F i) z = D k (r.r i) z * quotient (d.A i) (U k (r.r i) z) := by
  have hk : 2 < k := by have := r.hk; omega
  have hr := r.hr i
  have hu := U_maps hk hr hz
  refine reciprocal_quotient (U_deriv (by omega) hr hz)
    ((d.charts i).left_inner.differentiableAt ((open_H _ _).mem_nhds hu))
    (d.avoid i _ (H_land _ _ hu)).1 ?_
  filter_upwards [(open_slit k).mem_nhds hz] with w hw
  exact joined_left (slit_subset k hw)

theorem right_rate (hz : z ∈ both k) (hy : π/k < z.im) :
    -quotient (d.F i) z = conj (D k (r.r i) (mirror k z)) *
        quotient (d.B i) (conj (U k (r.r i) (mirror k z))) := by
  have hk : 2 < k := by have := r.hk; omega
  have hr := r.hr i
  have ho : IsOpen (conj '' H k (r.r i)) := conjCLE.toHomeomorph.isOpenMap _ (open_H _ _)
  have hm := mirror_upper hz hy
  have hu := U_maps hk hr hm
  refine reciprocal_quotient (mirror_derivative (U_deriv (by omega) hr hm))
    ((d.charts i).right_inner.differentiableAt (ho.mem_nhds (mem_image_of_mem _ hu)))
    (d.avoid i _ (H_land _ _ hu)).2 ?_
  filter_upwards [(both_open k).mem_nhds hz,continuous_im.continuousAt.eventually
    (lt_mem_nhds hy)] with w hw hw'
  exact (d.halves i).joined_right hk hr ⟨hw'.le,hw.2.le⟩

end Developing
end
end HeunSpectralTrees.Finite.High
