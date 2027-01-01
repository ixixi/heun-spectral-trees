module

public import HeunSpectralTrees.Finite.BoxRatios
public import HeunSpectralTrees.Finite.BoxPhase

@[expose] public section

/-! # Soundness of the pointwise cost bound -/

namespace HeunSpectralTrees.Finite.High.Datum

open HeunSpectralTrees.Finite.High.Interval

noncomputable section

def upperCost (x : Datum) (X : Box) :=
  r₀ x.b x.F (x.Vupper X) x.W x.Y +
  (r₁ x.b x.F (x.Vupper X) x.W x.Y x.R (x.MC X))^2/(4*(x.d-x.r2))

theorem W_pos (x : Datum) : 0 < x.W :=
  mul_pos (mul_pos (by norm_num) x.dom.hp) x.dom.hD

theorem mixed_nonneg (x : Datum) : 0 ≤ mixed x.b x.W :=
  div_nonneg (mul_nonneg (mul_nonneg (by unfold C; norm_num) x.bounds.hb) x.W_pos.le)
    (by norm_num)

theorem quad_nonneg (x : Datum) : 0 ≤ quad x.b x.F :=
  div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) x.bounds.hF.le)
    (by norm_num)

namespace InBox

variable {x : Datum} {X : Box}

theorem cost_le (h : x.InBox X) : x.cost ≤ x.upperCost X := by
  have hy := x.bounds.hY.le
  have hv := x.V_le X
  have hm := x.mixed_nonneg
  have hq := x.quad_nonneg
  have hv₀ := x.V_pos.le
  have hj : 0 ≤ J*x.R/x.Y := div_nonneg
    (mul_nonneg (by unfold J; norm_num) x.bounds.hR.le) hy
  have hq₂ := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hq
  apply add_le_add
  · exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hv hm)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv₀ hv 2) hq)) hy
  · apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) (sub_nonneg.mpr x.r2_lt.le))
    apply pow_le_pow_left₀ _ _ 2
    · exact add_nonneg x.Lstar_nonneg (mul_nonneg hj
        (add_nonneg hm (mul_nonneg hq₂ hv₀)))
    · exact add_le_add h.Lstar_le (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hq₂)) hj)

theorem hmixed (h : x.InBox X) : X.mixed.Covers (mixed x.b x.W) :=
  ((C_covers.mul h.hb).mul h.hW).div two_covers
    (mul_nonneg (mul_nonneg (by unfold C; norm_num) x.bounds.hb) x.W_pos.le) (by decide)

theorem hquad (h : x.InBox X) : (X.quad x.c).Covers (quad x.b x.F) := by
  rw [quad,← mul_pow]
  exact ((C_covers.mul h.hb).sq.mul h.hF).div four_covers
    (mul_nonneg (sq_nonneg _) x.bounds.hF.le) (by decide)

theorem hr₀ (h : x.InBox X) (hY : 0 < (X.Y x.c).lo) :
    (X.r₀ x.c).Covers (r₀ x.b x.F (x.Vupper X) x.W x.Y) := by
  unfold r₀
  rw [div_eq_inv_mul,← one_div]
  exact (h.hiy hY).mul ((h.hmixed.mul h.hV).add (h.hquad.mul h.hV.sq))

theorem hr₁ (h : x.InBox X) (hY : 0 < (X.Y x.c).lo) :
    (X.r₁ x.c).Covers (r₁ x.b x.F (x.Vupper X) x.W x.Y x.R (x.MC X)) := by
  unfold r₁
  rw [mul_div_assoc]
  exact h.hMC.add ((J_covers.mul (h.hsy hY)).mul
    (h.hmixed.add ((two_covers.mul h.hquad).mul h.hV)))

theorem hr₂ (h : x.InBox X) (hY : 0 < (X.Y x.c).lo) :
    (X.r₂ x.c).Covers x.r2 := by
  rw [show x.r2 = quad x.b x.F*J^2*(x.R^2/x.Y) by unfold r2 r₂ Y; ring]
  exact (h.hquad.mul J_covers.sq).mul (h.hty hY)

theorem hcost (h : x.InBox X) (ha : x.c.accept X = true) :
    (X.cost x.c).Covers (x.upperCost X) := by
  obtain ⟨hr,hY,_⟩ := h.guard ha
  have hden : (rational x.c.d-X.r₂ x.c).Covers (x.d-x.r2) :=
    (mil x.c.d).sub (h.hr₂ hY)
  have hpos : 0 < (rational x.c.d-X.r₂ x.c).lo := sub_pos.mpr hr
  have hprod : 1*scale ≤ (point 4).lo*(rational x.c.d-X.r₂ x.c).lo := by
    change 1*1000000000 ≤ 4000000000*(rational x.c.d-X.r₂ x.c).lo
    omega
  have hmul := four_covers.mul_floor hden (by decide) hpos.le hprod
  exact (h.hr₀ hY).add ((h.hr₁ hY).sq.div (four_covers.mul hden) (sq_nonneg _)
    (lt_of_lt_of_le (by decide : (0:ℤ) < 1) hmul))

theorem cost_bound (h : x.InBox X) (ha : x.c.accept X = true) :
    (scale : ℝ)*x.cost ≤ ((X.cost x.c).hi:ℝ) :=
  (mul_le_mul_of_nonneg_left h.cost_le scale_pos_real.le).trans (h.hcost ha).2

end InBox
end
end HeunSpectralTrees.Finite.High.Datum
