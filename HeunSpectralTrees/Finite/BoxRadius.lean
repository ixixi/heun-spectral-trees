module

public import HeunSpectralTrees.Finite.BoxInputs

@[expose] public section

/-! # One-sided treatment of the radius

When division is not bounded the interval encloses an auxiliary radius.
Only its lower bound is used for the true radius. In particular the cap
is never applied to the true upper bound for G.
-/

namespace HeunSpectralTrees.Finite.High.Datum

open HeunSpectralTrees.Finite.High.Interval

noncomputable section

def radius (x : Datum) (X : Box) : ℝ :=
  if X.bounded x.c then x.R else min 100 x.R

variable {x : Datum} {X : Box}

theorem radius_pos (x : Datum) (X : Box) : 0 < x.radius X := by
  unfold radius
  split
  · exact x.bounds.hR
  · exact lt_min (by norm_num) x.bounds.hR

theorem radius_le (x : Datum) (X : Box) : x.radius X ≤ x.R := by
  unfold radius
  split
  · exact le_rfl
  · exact min_le_right _ _

theorem radius_exact (h : X.bounded x.c = true) : x.radius X = x.R := by
  rw [radius,ite_eq_left h]

namespace InBox

theorem hR (h : x.InBox X) : (X.R x.c).Covers (x.radius X) := by
  have ha : X.xp.Covers (x.D*x.p) := h.hD.mul h.hp
  have hdp := (mul_pos x.dom.hD x.dom.hp).le
  have hl := ha.div_lower h.ht hdp x.bounds.ht
  change (((X.xp.lo*scale/(X.t x.c).hi : ℤ) : ℝ)) ≤ (scale : ℝ)*x.R at hl
  by_cases e : X.bounded x.c = true
  · have et := (of_decide_eq_true e : 0 < (X.t x.c).lo ∧
        X.xp.hi*scale ≤ (X.t x.c).lo*Box.cap).1
    rw [radius_exact e]
    unfold Box.R Box.rl
    rw [ite_eq_left e]
    refine ⟨?_,(ha.div h.ht hdp et).2⟩
    rw [cast_min]
    exact min_le_of_right_le hl
  · unfold Box.R Box.rl radius
    rw [ite_eq_right e,ite_eq_right e]
    have hcap : (Box.cap : ℝ) = (scale : ℝ)*100 := by
      rw [Box.cap,Int.cast_mul,Int.cast_ofNat,mul_comm]
    simp only [Covers,cast_min,hcap,mul_min_of_nonneg _ _ scale_pos_real.le]
    exact ⟨min_le_min le_rfl hl,min_le_left _ _⟩

theorem hG (h : x.InBox X) : (X.G x.c).Covers x.G := by
  have hm : (X.G' x.c).Covers (x.radius X*x.z) := h.hR.mul h.hz
  have hlo : ((X.G' x.c).lo : ℝ) ≤ (scale : ℝ)*x.G :=
    hm.1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (x.radius_le X) x.dom.hz.le) scale_pos_real.le)
  have hhi := (mul_le_mul_of_nonneg_left x.bounds.hGD scale_pos_real.le).trans h.hD.2
  unfold Box.G
  constructor
  · rw [cast_max,Int.cast_zero]
    exact max_le (mul_pos scale_pos_real x.bounds.hG).le hlo
  · split
    next e =>
      rw [radius_exact e] at hm
      rw [cast_min]
      exact le_min hm.2 hhi
    next => exact hhi

theorem hF (h : x.InBox X) : (X.F x.c).Covers x.F := h.hG.mul h.hv

theorem hY (h : x.InBox X) : ((X.Y x.c).lo : ℝ) ≤ (scale : ℝ)*x.Y := by
  have h15 : (rational 1500).Covers (3/2) := by convert mil 1500 using 1; norm_num
  have hy : (X.Y x.c).Covers (denom (x.radius X) x.ρ x.d x.G x.v) :=
    (B_covers.add ((J_covers.mul h.hR.sq).mul h.hg)).add
      (((mil x.c.d).mul h.hG).mul (two_covers.sub (h15.mul h.hv)))
  refine hy.1.trans (mul_le_mul_of_nonneg_left ?_ scale_pos_real.le)
  have hsq := pow_le_pow_left₀ (x.radius_pos X).le (x.radius_le X) 2
  have hg : 0 ≤ 1-x.ρ/2 := le_trans (by norm_num : (0:ℝ) ≤ 1/2) x.bounds.hg
  unfold Y denom
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq (by unfold J; norm_num)) hg)) le_rfl

theorem hiy (h : x.InBox X) (hY : 0 < (X.Y x.c).lo) : (X.iy x.c).Covers (1/x.Y) := by
  have hceil : (scale : ℝ)*scale ≤
      (ceilDiv (scale*scale) (X.Y x.c).lo : ℝ) * ((X.Y x.c).lo : ℝ) := by
    have hh : ((-(scale*scale) / (X.Y x.c).lo : ℤ) : ℝ) * ((X.Y x.c).lo : ℝ) ≤
        -((scale : ℝ)*scale) := by exact_mod_cast Int.ediv_mul_le (-(scale*scale)) hY.ne'
    rw [ceilDiv,Int.cast_neg,neg_mul]
    linarith
  have hlo : (0:ℝ) < (X.Y x.c).lo := by exact_mod_cast hY
  have hinv := one_div_pos.mpr x.bounds.hY
  have hn := (mul_pos scale_pos_real hinv).le
  refine ⟨by simpa [Box.iy] using hn,(mul_le_mul_iff_left₀ hlo).mp ?_⟩
  refine (mul_le_mul_of_nonneg_left h.hY hn).trans ?_
  rw [show (scale : ℝ)*(1/x.Y)*(scale*x.Y) = scale*scale by
    have := x.bounds.hY
    field_simp]
  exact hceil

end InBox
end
end HeunSpectralTrees.Finite.High.Datum
