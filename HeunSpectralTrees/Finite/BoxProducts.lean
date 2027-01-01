module

public import HeunSpectralTrees.Finite.BoxInputs

@[expose] public section

/-! # Positivity of the denominators in the auxiliary ratio tests -/

namespace HeunSpectralTrees.Finite.High

namespace Interval

variable {a b : Interval} {x y : ℝ}

theorem Covers.ordered (ha : a.Covers x) : a.lo ≤ a.hi := by
  exact_mod_cast ha.1.trans ha.2

theorem Covers.mul_floor (ha : a.Covers x) (hb : b.Covers y) {l : ℤ}
    (hx : 0 ≤ a.lo) (hy : 0 ≤ b.lo) (h : l*scale ≤ a.lo*b.lo) :
    l ≤ (a*b).lo := by
  change l ≤ (Interval.mul a b).lo
  simp only [Interval.mul]
  apply (Int.le_ediv_iff_mul_le scale_pos).mpr
  have ht := h.trans (mul_le_mul_of_nonneg_right ha.ordered hy)
  exact le_min (le_min h (h.trans (mul_le_mul_of_nonneg_left hb.ordered hx)))
    (le_min ht (ht.trans (mul_le_mul_of_nonneg_left hb.ordered (hx.trans ha.ordered))))

theorem Covers.bot_le (ha : a.Covers x) (hb : b.Covers y) (h : x ≤ y) :
    (a.bot b).Covers x := by
  rw [← min_eq_left h]
  exact ha.bot hb

end Interval

namespace Datum.InBox

open HeunSpectralTrees.Finite.High.Interval

variable {x : Datum} {X : Box}

theorem g_floor (h : x.InBox X) : 500000000 ≤ X.g.lo := by
  have h1 := h.hρ.ordered
  have h2 : X.ρ.hi ≤ scale := min_le_right _ _
  change 500000000 ≤ (Interval.sub (point 1) (Interval.mul (rational 500) X.ρ)).lo
  rw [show rational 500 = ⟨500000000,500000000⟩ by decide]
  simp only [Interval.sub,point,Interval.mul,ceilDiv,scale,max_self] at *
  omega

theorem Jg_floor (h : x.InBox X) : 260000000 ≤ (rational 520*X.g).lo := by
  have hg := h.g_floor
  apply J_covers.mul_floor h.hg (by decide) (by omega)
  change 260000000 * 1000000000 ≤ 520000000 * X.g.lo
  omega

theorem JgR_pos (h : x.InBox X) {r : Interval} {R : ℝ}
    (hr : r.Covers R) (hl : scale < r.lo) : 0 < (rational 520*X.g*r).lo := by
  have h1 := h.Jg_floor
  have h2 := scale_pos.trans hl
  have h3 : 1*scale ≤ (rational 520*X.g).lo*r.lo := by
    exact (mul_le_mul (by omega : (1:ℤ) ≤ (rational 520*X.g).lo) hl.le scale_pos.le
      (by omega))
  exact (show (0:ℤ) < 1 by decide).trans_le
    ((J_covers.mul h.hg).mul_floor hr (by omega) h2.le h3)

end Datum.InBox
end HeunSpectralTrees.Finite.High
