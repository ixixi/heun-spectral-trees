module

public import HeunSpectralTrees.Finite.BoxProducts
public import HeunSpectralTrees.Finite.BoxRadius

@[expose] public section

/-! # Enclosures for the three ratios used in the cost -/

namespace HeunSpectralTrees.Finite.High.Datum

open HeunSpectralTrees.Finite.High.Interval

variable {x : Datum} {X : Box}

theorem Jg_pos (x : Datum) : 0 < J*x.g :=
  mul_pos (by unfold J; norm_num) ((by norm_num : (0:ℝ) < 1/2).trans_le x.bounds.hg)

theorem JgR_le (x : Datum) : x.R^2*(J*x.g) ≤ x.Y := by
  have hd : 0 ≤ x.d := le_trans (by norm_num : (0:ℝ) ≤ 33/20) x.bounds.hd
  have hpos := mul_nonneg (mul_nonneg hd x.bounds.hG.le)
    (show 0 ≤ 2-(3:ℝ)/2*x.v by linarith [x.dom.hv'])
  unfold Y denom g
  linarith only [hpos,show 0 ≤ B by unfold B; norm_num]

theorem sy_upper (x : Datum) (X : Box) : x.R/x.Y ≤ 1/(J*x.g*x.radius X) := by
  rw [div_le_div_iff₀ x.bounds.hY (mul_pos x.Jg_pos (x.radius_pos X)),one_mul]
  calc
    _ = x.R*x.radius X*(J*x.g) := by ring
    _ ≤ x.R^2*(J*x.g) := mul_le_mul_of_nonneg_right (by
        rw [pow_two]; exact mul_le_mul_of_nonneg_left (x.radius_le X) x.bounds.hR.le)
        x.Jg_pos.le
    _ ≤ _ := x.JgR_le

theorem ty_upper (x : Datum) : x.R^2/x.Y ≤ 1/(J*x.g) := by
  rw [div_le_div_iff₀ x.bounds.hY x.Jg_pos,one_mul]
  exact x.JgR_le

namespace InBox

theorem hsy₀ (x : Datum) : Box.sy₀.Covers (x.R/x.Y) := by
  have hc : (rational 647).Covers (647/1000) := by simpa using mil 647
  exact hc.bound (div_nonneg x.bounds.hR.le x.bounds.hY.le)
    (ratio_bound x.bounds.hρ' (le_trans (by norm_num : (0:ℝ) ≤ 33/20) x.bounds.hd)
      x.bounds.hG.le x.dom.hv').le

theorem hsy₁ (h : x.InBox X) : (X.sy₁ x.c).Covers (x.R/x.Y) := by
  unfold Box.sy₁
  split
  next e =>
    exact (hsy₀ x).bot_le
      (one_covers.div ((J_covers.mul h.hg).mul h.hR) zero_le_one (h.JgR_pos h.hR e))
      (x.sy_upper X)
  next => exact hsy₀ x

theorem hty₀ (h : x.InBox X) : X.ty₀.Covers (x.R^2/x.Y) := by
  have hl := h.Jg_floor
  exact (one_covers.div (J_covers.mul h.hg) zero_le_one (by omega)).bound
    (div_nonneg (sq_nonneg _) x.bounds.hY.le) x.ty_upper

theorem hsy (h : x.InBox X) (hY : 0 < (X.Y x.c).lo) :
    (X.sy x.c).Covers (x.R/x.Y) := by
  unfold Box.sy
  split
  next e =>
    have hh := h.hR
    rw [radius_exact e] at hh
    have hm := hh.mul (h.hiy hY)
    rw [← mul_div_assoc,mul_one] at hm
    exact h.hsy₁.bot_le hm le_rfl
  next => exact h.hsy₁

theorem hty (h : x.InBox X) (hY : 0 < (X.Y x.c).lo) :
    (X.ty x.c).Covers (x.R^2/x.Y) := by
  unfold Box.ty
  split
  next e =>
    have hh := h.hR
    rw [radius_exact e] at hh
    have hm := hh.sq.mul (h.hiy hY)
    rw [← mul_div_assoc,mul_one] at hm
    exact h.hty₀.bot_le hm le_rfl
  next => exact h.hty₀

end InBox
end HeunSpectralTrees.Finite.High.Datum
