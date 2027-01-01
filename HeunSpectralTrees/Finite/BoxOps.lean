module

public import HeunSpectralTrees.Finite.BoxCalculation
public import HeunSpectralTrees.Finite.BoxProof

@[expose] public section

/-! # Extremal bounds, the midpoint identity, and one-sided division -/

namespace HeunSpectralTrees.Finite.High

namespace Interval

theorem cast_min (i j : ℤ) : ((min i j : ℤ) : ℝ) = min (i : ℝ) j := by
  simp [min_def]

theorem cast_max (i j : ℤ) : ((max i j : ℤ) : ℝ) = max (i : ℝ) j := by
  simp [max_def]

variable {a b : Interval} {x y : ℝ}

theorem Covers.top (hx : a.Covers x) (hy : b.Covers y) : (a.top b).Covers (max x y) := by
  simp only [Covers, Interval.top, cast_max, mul_max_of_nonneg _ _ scale_pos_real.le]
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩

theorem Covers.bot (hx : a.Covers x) (hy : b.Covers y) : (a.bot b).Covers (min x y) := by
  simp only [Covers, Interval.bot, cast_min, mul_min_of_nonneg _ _ scale_pos_real.le]
  exact ⟨min_le_min hx.1 hy.1, min_le_min hx.2 hy.2⟩

theorem Covers.bound (hy : a.Covers y) (hx : 0 ≤ x) (h : x ≤ y) :
    Covers ⟨0,a.hi⟩ x :=
  ⟨by simpa using mul_nonneg scale_pos_real.le hx,
   (mul_le_mul_of_nonneg_left h scale_pos_real.le).trans hy.2⟩

theorem unit_covers (hx : 0 ≤ x) (hx' : x ≤ 1) : Covers ⟨0,scale⟩ x :=
  ⟨by simpa using mul_nonneg scale_pos_real.le hx,
   by simpa using mul_le_mul_of_nonneg_left hx' scale_pos_real.le⟩

theorem Covers.unit (ha : a.Covers x) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    a.unit.Covers x := ha.meet (unit_covers hx hx')

theorem Covers.lo_zero (ha : a.Covers x) (hx : 0 ≤ x) :
    Covers ⟨max 0 a.lo, a.hi⟩ x := by
  refine ⟨?_,ha.2⟩
  rw [cast_max, Int.cast_zero]
  exact max_le (mul_nonneg scale_pos_real.le hx) ha.1

theorem Covers.hi_nonneg (ha : a.Covers x) (hx : 0 ≤ x) : 0 ≤ a.hi := by
  have h := (mul_nonneg scale_pos_real.le hx).trans ha.2
  exact_mod_cast h

theorem Covers.hi_pos (ha : a.Covers x) (hx : 0 < x) : 0 < a.hi := by
  have h := (mul_pos scale_pos_real hx).trans_le ha.2
  exact_mod_cast h

theorem Covers.pos (ha : a.Covers x) (h : 0 < a.lo) : 0 < x :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by exact_mod_cast h) ha.1) scale_pos_real.le

theorem Covers.div_lower (ha : a.Covers x) (hb : b.Covers y) (hx : 0 ≤ x) (hy : 0 < y) :
    (((a.lo * scale / b.hi : ℤ) : ℝ)) ≤ (scale : ℝ)*(x/y) := by
  have hl : ((a.lo * scale / b.hi : ℤ) : ℝ) * (b.hi : ℝ) ≤ (a.lo : ℝ) * scale := by
    exact_mod_cast Int.ediv_mul_le (a.lo*scale) (hb.hi_pos hy).ne'
  have ha' := mul_le_mul_of_nonneg_right ha.1 scale_pos_real.le
  rw [show (scale : ℝ)*x*scale = scale*(x/y)*(scale*y) by field_simp] at ha'
  exact (mul_le_mul_iff_left₀ ((mul_pos scale_pos_real hy).trans_le hb.2)).mp
    (hl.trans (ha'.trans (mul_le_mul_of_nonneg_left hb.2
      (mul_nonneg scale_pos_real.le (div_nonneg hx hy.le)))))

theorem mid_covers (p : Interval) :
    Covers ⟨p.mid,p.mid⟩ ((p.mid : ℝ) / scale) := by
  simp [Covers, mul_div_cancel₀ _ scale_pos_real.ne']

end Interval

namespace Coefficients

open HeunSpectralTrees.Finite.High.Interval

theorem positiveFraction_le {a b : Interval} {x y : ℝ}
    (ha : a.Covers x) (hb : b.Covers y) (hx : 0 ≤ x) (hy : 0 < y) :
    (positiveFraction a b : ℝ) ≤ (scale : ℝ)*(x/y) := by
  rw [positiveFraction, ite_eq_left (hb.hi_pos hy)]
  exact ha.div_lower hb hx hy

theorem polynomialPart_covers {a b c p w : Interval} {A B C P W : ℝ}
    (ha : a.Covers A) (hb : b.Covers B) (hc : c.Covers C)
    (hp : p.Covers P) (hw : w.Covers W) (n : ℤ) :
    (polynomialPart a b c p w n).Covers
      ((n : ℝ)*(A+B*P+C*P^2) + W*(B+2*C*P)) := by
  have hm := mid_covers p
  have h := ((point_covers n).mul ((ha.add (hm.mul (hb.add (hc.mul hm)))).add
    ((hp.sub hm).mul (hb.add (hc.mul (hp.add hm)))))).add
      (hw.mul (hb.add (((point_covers 2).mul hc).mul hp)))
  norm_num only [Int.cast_ofNat] at h
  convert h using 1
  · rfl
  · ring

end Coefficients
end HeunSpectralTrees.Finite.High
