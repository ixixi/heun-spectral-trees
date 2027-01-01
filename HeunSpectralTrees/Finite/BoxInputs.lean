module

public import HeunSpectralTrees.Finite.BoxStages
public import HeunSpectralTrees.Finite.BoxPoint

@[expose] public section

/-! # A point in a tested box, up to the reciprocal of the radial scale -/

namespace HeunSpectralTrees.Finite.High

namespace Interval

theorem one_covers : (point 1).Covers 1 := by simpa using point_covers 1
theorem two_covers : (point 2).Covers 2 := by simpa using point_covers 2
theorem four_covers : (point 4).Covers 4 := by simpa using point_covers 4

theorem mil (n : ℤ) : (rational n).Covers ((n : ℝ)/1000) := by
  simpa using rational_covers n 1000 (by decide)

theorem B_covers : (rational 2300).Covers B := by convert mil 2300 using 1; norm_num [B]
theorem J_covers : (rational 520).Covers J := by convert mil 520 using 1; norm_num [J]
theorem C_covers : (rational 1814).Covers C := by convert mil 1814 using 1; norm_num [C]
theorem half_covers : (rational 500).Covers (1/2) := by convert mil 500 using 1; norm_num

end Interval

namespace Datum

structure InBox (x : Datum) (X : Box) : Prop where
  hp : X.p.Covers x.p
  hz : X.z.Covers x.z
  hD : X.D.Covers x.D
  hv : X.v.Covers x.v

theorem in_initial (x : Datum) : x.InBox x.c.initial := by
  obtain ⟨a,b,c,d⟩ := x.valid.initial_covers x.dom
  exact ⟨a,b,c,d⟩

namespace InBox

open HeunSpectralTrees.Finite.High.Interval

variable {x : Datum} {X : Box}

theorem hy (h : x.InBox X) : X.y.Covers x.y := one_covers.sub h.hp

theorem hr' (h : x.InBox X) : (X.r' x.c).Covers x.r := x.valid.ranges.1.sub h.hp

theorem hr (h : x.InBox X) : (X.r x.c).Covers x.r := h.hr'.lo_zero x.bounds.hr

theorem hρ' (h : x.InBox X) : X.ρ'.Covers x.ρ := by
  rw [show x.ρ = 1-x.p*(1-x.z) by unfold Datum.ρ; ring]
  exact one_covers.sub (h.hp.mul (one_covers.sub h.hz))

theorem hρ (h : x.InBox X) : X.ρ.Covers x.ρ := h.hρ'.unit x.bounds.hρ x.bounds.hρ'

theorem ht (h : x.InBox X) : (X.t x.c).Covers x.t := by
  have hi : x.c.invN.Covers (invN x.k) := x.valid.ranges.2
  have h1 : (X.t₁ x.c).Covers x.t := by
    rw [show x.t = 1-x.p*(1-invN x.k-x.z) by unfold Datum.t Datum.ρ; ring]
    exact one_covers.sub (h.hp.mul ((one_covers.sub hi).sub h.hz))
  have h2 : (X.t₂ x.c).Covers x.t := h.hρ.add (h.hp.mul hi)
  simp only [Box.t,Covers,cast_min,cast_max]
  exact ⟨max_le (max_le h1.1 (hi.1.trans
    (mul_le_mul_of_nonneg_left x.bounds.hti scale_pos_real.le))) h2.1,le_min h1.2 h2.2⟩

theorem hu (h : x.InBox X) : X.u.Covers x.u := h.hz.mul h.hv

theorem hb (h : x.InBox X) : X.b.Covers x.b := h.hp.mul (one_covers.sub h.hu)

theorem hW (h : x.InBox X) : X.W.Covers x.W := by
  have hw : (rational 1526).Covers (1526/1000) := by simpa using mil 1526
  exact (hw.mul h.hp).mul h.hD

theorem hg (h : x.InBox X) : X.g.Covers x.g := by
  rw [show x.g = 1-1/2*x.ρ by unfold Datum.g; ring]
  exact one_covers.sub (half_covers.mul h.hρ)

theorem hH (h : x.InBox X) : (X.H x.c).Covers x.H := by
  unfold Box.H
  split
  next e =>
    exact ((h.hD.mul h.hρ).div h.ht (mul_nonneg x.dom.hD.le x.bounds.hρ) e.1).unit
      x.bounds.hH x.bounds.hH'
  next => exact unit_covers x.bounds.hH x.bounds.hH'

theorem guard (h : x.InBox X) (ha : x.c.accept X = true) :
    (X.r₂ x.c).hi < (rational x.c.d).lo ∧ 0 < (X.Y x.c).lo ∧ 0 ≤ X.margin x.c := by
  have hr := h.hr'.hi_nonneg x.bounds.hr
  have hρ := h.hρ'.hi_nonneg x.bounds.hρ
  have ht := h.ht.hi_pos x.bounds.ht
  rw [Box.stages,ite_eq_right (not_or_intro (not_lt.mpr hr) (not_lt.mpr hρ)),
    ite_eq_right (not_le.mpr ht)] at ha
  split at ha
  · contradiction
  next e => exact ⟨lt_of_not_ge (fun h₁ => e (.inl h₁)), lt_of_not_ge (fun h₂ => e (.inr h₂)),
    of_decide_eq_true ha⟩

end InBox
end Datum
end HeunSpectralTrees.Finite.High
