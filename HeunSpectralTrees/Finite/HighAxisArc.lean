module

public import HeunSpectralTrees.Finite.HighMovingArc

@[expose] public section

/-! # The positive and negative arcs adjacent to a fixed seam -/

namespace HeunSpectralTrees.Finite.High

open Real Set Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)}

structure AxisArc (v : Trace x j l) (i : Fin (k+1)) where
  a : ℝ
  sign : ℝ
  w : ℝ → ℝ
  base : a = 0 ∨ a = 1
  width : ∀ t, w t*sign = Phase.width x i t
  bound : ∀ t, a+w t ∈ Icc (0:ℝ) 1
  dw : ∀ t, HasDerivAt w (-x.slope i t*w t) t
  velocity : ∀ t, ∀ y ∈ uIcc a (a+w t), v.v t (2*π*y) = x.slope i t*(2*π*(y-a))

theorem width_le (x : Sectors k) (i : Fin (k+1)) (t : ℝ) : Phase.width x i t ≤ 1 := by
  rw [← x.widths_sum t]
  exact Finset.single_le_sum (f := fun i => Phase.width x i t)
    (fun i _ => (Phase.width_pos x i t).le) (Finset.mem_univ _)

namespace Trace

variable (v : Trace x j l)

def right : AxisArc v j where
  a := 0
  sign := 1
  w := Phase.width x j
  base := Or.inl rfl
  width t := mul_one _
  bound t := by rw [zero_add]; exact ⟨(Phase.width_pos x j t).le,width_le x j t⟩
  dw := x.dwidth j
  velocity t y hy := by
    have hw := Phase.width_pos x j t
    rw [zero_add,uIcc_of_le hw.le] at hy
    have h := v.plus t (y/Phase.width x j t)
      ⟨div_nonneg hy.1 hw.le,(div_le_one hw).mpr hy.2⟩
    rw [mul_assoc,mul_div_cancel₀ _ hw.ne'] at h
    rwa [sub_zero]

def left : AxisArc v l where
  a := 1
  sign := -1
  w t := -Phase.width x l t
  base := Or.inr rfl
  width t := by ring
  bound t := by
    constructor <;> linarith [width_le x l t,Phase.width_pos x l t]
  dw t := by
    convert (x.dwidth l t).neg using 1
    ring
  velocity t y hy := by
    have hw := Phase.width_pos x l t
    rw [uIcc_of_ge (by linarith : 1+-Phase.width x l t ≤ 1)] at hy
    have h := v.minus t ((1-y)/Phase.width x l t)
      ⟨div_nonneg (sub_nonneg.mpr hy.2) hw.le,(div_le_one hw).mpr (by linarith [hy.1])⟩
    have he : 2*π*(-Phase.width x l t)*((1-y)/Phase.width x l t) = 2*π*(y-1) := by
      field_simp
      ring
    rw [he] at h
    rw [show 2*π*y = 2*π*(y-1)+2*π by ring,(v.transport t).period]
    exact h

end Trace

namespace AxisArc

variable {v : Trace x j l} {i : Fin (k+1)} (a : AxisArc v i)

theorem width_ne (t : ℝ) : a.w t ≠ 0 :=
  left_ne_zero_of_mul (by rw [a.width]; exact (Phase.width_pos x i t).ne' : a.w t*a.sign ≠ 0)

theorem derivative (u : Transported v) (t : ℝ) :
    HasDerivAt (u.averageAt a.w) (u.averageAt a.w t-
      Complex.I/(2*π*(a.w t:ℂ))*u.jump a.a a.w t) t :=
  u.daverage t a.a (x.slope i t) a.base (a.bound t)
    (continuous_iff_continuousAt.mpr (fun y => (a.dw y).continuousAt))
    (a.dw t) a.width_ne (a.velocity t)

end AxisArc
end
end HeunSpectralTrees.Finite.High
