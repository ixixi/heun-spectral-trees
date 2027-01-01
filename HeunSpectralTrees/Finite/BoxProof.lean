module

public import HeunSpectralTrees.Finite.Boxes
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Inclusion and recursive verification of a closed box -/

namespace HeunSpectralTrees.Finite.High

theorem scale_pos : 0 < scale := by unfold scale; decide
theorem scale_pos_real : (0 : ℝ) < scale := by exact_mod_cast scale_pos

namespace Interval

def Covers (a : Interval) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ (scale : ℝ)*x ∧ (scale : ℝ)*x ≤ (a.hi : ℝ)

private theorem div_lo {p q : ℤ} (hq : 0 < q) :
    (((p / q : ℤ) : ℝ) * (q : ℝ)) ≤ (p : ℝ) := by
  exact_mod_cast Int.ediv_mul_le p hq.ne'

private theorem div_hi {p q : ℤ} (hq : 0 < q) :
    (p : ℝ) ≤ (ceilDiv p q : ℝ) * (q : ℝ) := by
  have h := div_lo (p := -p) hq
  rw [Int.cast_neg] at h
  rw [ceilDiv, Int.cast_neg, neg_mul]
  linarith

theorem rational_covers (n d : ℤ) (hd : 0 < d) : (rational n d).Covers ((n : ℝ)/d) := by
  have h : 0 < (d : ℝ) := by exact_mod_cast hd
  have hl := div_lo (p := n*scale) hd
  have hr := div_hi (p := n*scale) hd
  rw [Int.cast_mul] at hl hr
  simp only [Covers, rational, ← mul_div_assoc]
  constructor
  · rw [le_div_iff₀ h]
    rwa [mul_comm (scale : ℝ)]
  · rw [div_le_iff₀ h]
    rwa [mul_comm (scale : ℝ)]

theorem point_covers (n : ℤ) : (point n).Covers n := by
  simp [Covers, point, mul_comm]

variable {a b : Interval} {x y : ℝ}

theorem Covers.add (hx : a.Covers x) (hy : b.Covers y) : (a+b).Covers (x+y) := by
  change (Interval.add a b).Covers _
  simp only [Covers, Interval.add, Int.cast_add, mul_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem Covers.sub (hx : a.Covers x) (hy : b.Covers y) : (a-b).Covers (x-y) := by
  change (Interval.sub a b).Covers _
  simp only [Covers, Interval.sub, Int.cast_sub, mul_sub]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

private theorem product_range {l h z : ℝ} (hz : l ≤ z ∧ z ≤ h) (w : ℝ) :
    min (l*w) (h*w) ≤ z*w ∧ z*w ≤ max (l*w) (h*w) := by
  rcases le_total 0 w with hp|hn
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hz.1 hp),
      le_max_of_le_right (mul_le_mul_of_nonneg_right hz.2 hp)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hz.2 hn),
      le_max_of_le_left (mul_le_mul_of_nonpos_right hz.1 hn)⟩

private theorem castMin (i j : ℤ) : ((min i j : ℤ) : ℝ) = min (i : ℝ) j := by
  simp [min_def]

private theorem castMax (i j : ℤ) : ((max i j : ℤ) : ℝ) = max (i : ℝ) j := by
  simp [max_def]

private theorem product_box {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
      x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have ha := product_range hy a
  have hb := product_range hy b
  rw [mul_comm c a, mul_comm d a, mul_comm y a] at ha
  rw [mul_comm c b, mul_comm d b, mul_comm y b] at hb
  exact ⟨(min_le_min ha.1 hb.1).trans (product_range hx y).1,
    (product_range hx y).2.trans (max_le_max ha.2 hb.2)⟩

theorem Covers.mul (hx : a.Covers x) (hy : b.Covers y) : (a*b).Covers (x*y) := by
  let l := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
  let h := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
  have hl := div_lo (p := l) scale_pos
  have hh := div_hi (p := h) scale_pos
  have hz : (l : ℝ) ≤ ((scale : ℝ)*x)*(scale*y) ∧
      ((scale : ℝ)*x)*(scale*y) ≤ (h : ℝ) := by
    simp only [l, h, castMin, castMax, Int.cast_mul]
    exact product_box hx hy
  rw [show ((scale : ℝ)*x)*(scale*y) = scale*(x*y)*scale by ring] at hz
  exact ⟨(mul_le_mul_iff_left₀ scale_pos_real).mp (hl.trans hz.1),
    (mul_le_mul_iff_left₀ scale_pos_real).mp (hz.2.trans hh)⟩

theorem Covers.sq (hx : a.Covers x) : a.square.Covers (x^2) := by
  have hu := hx.mul hx
  rw [← pow_two] at hu
  unfold square
  split
  · exact hu
  · exact ⟨by simpa using mul_nonneg scale_pos_real.le (sq_nonneg x), hu.2⟩

theorem Covers.div (hx : a.Covers x) (hy : b.Covers y) (hx0 : 0 ≤ x)
    (hb : 0 < b.lo) : (a/b).Covers (x/y) := by
  have hb' : (0 : ℝ) < b.lo := by exact_mod_cast hb
  have hy' : 0 < (scale : ℝ) * y := hb'.trans_le hy.1
  have hy0 := pos_of_mul_pos_right hy' scale_pos_real.le
  have hb'' : 0 < b.hi := by exact_mod_cast hy'.trans_le hy.2
  have hl := div_lo (p := a.lo*scale) hb''
  have hh := div_hi (p := a.hi*scale) hb
  rw [Int.cast_mul] at hl hh
  have hn : 0 ≤ (scale : ℝ)*(x/y) := mul_nonneg scale_pos_real.le (div_nonneg hx0 hy0.le)
  have hq : (scale : ℝ)*x*scale = scale*(x/y)*(scale*y) := by field_simp
  have ha := mul_le_mul_of_nonneg_right hx.1 scale_pos_real.le
  have hc := mul_le_mul_of_nonneg_right hx.2 scale_pos_real.le
  rw [hq] at ha hc
  exact ⟨(mul_le_mul_iff_left₀ (hy'.trans_le hy.2)).mp
      (hl.trans (ha.trans (mul_le_mul_of_nonneg_left hy.2 hn))),
    (mul_le_mul_iff_left₀ hb').mp ((mul_le_mul_of_nonneg_left hy.1 hn).trans (hc.trans hh))⟩

theorem Covers.meet (hx : a.Covers x) (hy : b.Covers x) : (a.meet b).Covers x := by
  simp only [Covers, Interval.meet, castMin, castMax]
  exact ⟨max_le hx.1 hy.1, le_min hx.2 hy.2⟩

theorem Covers.split (hx : a.Covers x) : a.upper.Covers x ∨ a.lower.Covers x := by
  rcases le_total ((a.mid : ℤ) : ℝ) (scale*x) with ha|ha
  · exact Or.inl ⟨ha,hx.2⟩
  · exact Or.inr ⟨hx.1,ha⟩

end Interval

namespace Box

def Covers (a : Box) (p z D v : ℝ) : Prop :=
  a.p.Covers p ∧ a.z.Covers z ∧ a.D.Covers D ∧ a.v.Covers v

theorem split_covers {a : Box} {p z D v : ℝ} (h : a.Covers p z D v) (i : Fin 4) :
    (a.modify i Interval.upper).Covers p z D v ∨ (a.modify i Interval.lower).Covers p z D v := by
  obtain ⟨hp,hz,hD,hv⟩ := h
  obtain ⟨i,hi⟩ := i
  interval_cases i
  · exact hp.split.imp (fun e => ⟨e,hz,hD,hv⟩) (fun e => ⟨e,hz,hD,hv⟩)
  · exact hz.split.imp (fun e => ⟨hp,e,hD,hv⟩) (fun e => ⟨hp,e,hD,hv⟩)
  · exact hD.split.imp (fun e => ⟨hp,hz,e,hv⟩) (fun e => ⟨hp,hz,e,hv⟩)
  · exact hv.split.imp (fun e => ⟨hp,hz,hD,e⟩) (fun e => ⟨hp,hz,hD,e⟩)

theorem check_sound {accept : Box → Bool} {p z D v : ℝ} {C : Prop}
    (leaf : ∀ b : Box, b.Covers p z D v → accept b = true → C)
    {fuel : ℕ} {a : Box} (h : a.Covers p z D v) (ha : check accept fuel a = true) : C := by
  induction fuel generalizing a with
  | zero => exact leaf a h ha
  | succ n ih =>
    rw [check, Bool.or_eq_true, Bool.and_eq_true_iff] at ha
    rcases ha with hyes | ⟨hup,hlo⟩
    · exact leaf a h hyes
    rcases split_covers h a.direction with h'|h'
    · exact ih h' hup
    · exact ih h' hlo

end Box

end HeunSpectralTrees.Finite.High
