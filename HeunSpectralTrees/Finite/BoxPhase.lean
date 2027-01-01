module

public import HeunSpectralTrees.Finite.BoxInputs

@[expose] public section

/-! # Upper bounds for the two phase factors inside a closed box -/

namespace HeunSpectralTrees.Finite.High

open HeunSpectralTrees.Finite.High.Interval

noncomputable section

theorem hatπ_bound : Real.pi ≤ hatπ := by
  apply Real.pi_lt_d6.le.trans
  norm_num [hatπ]

theorem hatπ_covers : Box.pi.Covers hatπ := by
  simpa [Box.pi,hatπ] using rational_covers 3141593 1000000 (by decide)

namespace Datum

def Uupper (x : Datum) (X : Box) := if X.p.hi ≤ 1050*scale/1000 ∧ x.c.U = 837
  then (823 : ℝ)/1000 else (x.c.U : ℝ)/1000
def Vupper (x : Datum) (X : Box) := if 0 < X.p.lo then
  min (1450/1000 : ℝ) (max 1 (2*hatπ*(P x.k-1)/x.p)) else 1450/1000
def Lupper (x : Datum) (X : Box) := hatπ*x.b*x.Uupper X
def MC (x : Datum) (X : Box) := max (x.Lupper X+785/1000*x.M)
  (2/3*x.Lupper X+1092/1000*x.M)

variable {x : Datum} {X : Box}

theorem V_pos (x : Datum) : 0 < x.V := lt_min (by norm_num)
  (lt_max_of_lt_left (by norm_num))

theorem U_pos (x : Datum) : 0 < x.U := by
  have h : 823 ≤ x.c.U := (Coefficients.constants_bounds x.row).2.1
  unfold U
  split
  · norm_num
  · exact div_pos (by exact_mod_cast (show 0 < x.c.U by omega)) (by norm_num)

theorem P_sub (x : Datum) : P x.k-1 = 1/(x.k:ℝ) := by
  have hk : (0:ℝ) < x.k := by exact_mod_cast ((by decide : (0:ℕ) < 5).trans_le x.dom.hk)
  unfold P
  field_simp
  ring

theorem P_sub_pos (x : Datum) : 0 < P x.k-1 := by
  rw [x.P_sub]
  exact one_div_pos.mpr (by exact_mod_cast ((by decide : (0:ℕ) < 5).trans_le x.dom.hk))

theorem V_le (x : Datum) (X : Box) : x.V ≤ x.Vupper X := by
  unfold V Vupper
  split
  · refine min_le_min le_rfl (max_le_max le_rfl ?_)
    rw [x.P_sub,← mul_div_assoc,mul_one,div_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hatπ_bound (by norm_num)) (by have := x.dom.hp; positivity)
  · exact min_le_left _ _

theorem Lstar_nonneg (x : Datum) : 0 ≤ x.Lstar := by
  have hπ := Real.pi_pos.trans_le hatπ_bound
  have hL : 0 ≤ x.L := mul_nonneg (mul_nonneg hπ.le x.bounds.hb) x.U_pos.le
  have hM : 0 ≤ x.M := mul_nonneg (mul_nonneg (by unfold C; norm_num)
    (sub_nonneg.mpr x.bounds.hu')) x.bounds.ht.le
  exact le_max_of_le_left (add_nonneg hL (mul_nonneg (by norm_num) hM))

namespace InBox

theorem U_le (h : x.InBox X) : x.U ≤ x.Uupper X := by
  unfold Uupper
  split
  next e =>
    have hhi : (X.p.hi:ℝ) ≤ (scale:ℝ)*(1050/1000) := by
      have hc : (X.p.hi:ℝ) ≤ 1050000000 := by
        exact_mod_cast (show X.p.hi ≤ 1050000000 from e.1)
      exact hc.trans (by norm_num [scale])
    have hp := (mul_le_mul_iff_right₀ scale_pos_real).mp (h.hp.2.trans hhi)
    rw [U,ite_eq_left ⟨hp,e.2⟩]
  next =>
    unfold U
    split
    next e => rw [e.2]; norm_num
    next => exact le_rfl

theorem Lstar_le (h : x.InBox X) : x.Lstar ≤ x.MC X := by
  have hl : x.L ≤ x.Lupper X := mul_le_mul_of_nonneg_left h.U_le
    (mul_nonneg (Real.pi_pos.trans_le hatπ_bound).le x.bounds.hb)
  exact max_le_max (add_le_add hl le_rfl)
    (add_le_add (mul_le_mul_of_nonneg_left hl (by norm_num)) le_rfl)

theorem hU (x : Datum) (X : Box) : (X.U x.c).Covers (x.Uupper X) := by
  unfold Box.U Uupper
  split
  · simpa using mil 823
  · exact mil x.c.U

theorem hV (h : x.InBox X) : (X.V x.c).Covers (x.Vupper X) := by
  have h0 : Box.V₀.Covers (1450/1000) := by simpa [Box.V₀] using mil 1450
  unfold Box.V Vupper
  split
  next e =>
    have hx : x.c.pRange.Covers (P x.k) := x.valid.ranges.1
    have hπ := Real.pi_pos.trans_le hatπ_bound
    have hP := x.P_sub_pos
    exact h0.bot (one_covers.top (((two_covers.mul hatπ_covers).mul
      (hx.sub one_covers)).div h.hp (by positivity) e))
  next => exact h0

theorem hM (h : x.InBox X) : (X.M x.c).Covers x.M :=
  (C_covers.mul (one_covers.sub h.hu)).mul h.ht

theorem hMC (h : x.InBox X) : (X.MC x.c).Covers (x.MC X) := by
  have hl : (X.L x.c).Covers (x.Lupper X) := (hatπ_covers.mul h.hb).mul (hU x X)
  have h1 : (rational 785).Covers (785/1000) := by simpa using mil 785
  have h2 : (rational 2 3).Covers (2/3) := by simpa using rational_covers 2 3 (by decide)
  have h3 : (rational 1092).Covers (1092/1000) := by simpa using mil 1092
  exact (hl.add (h1.mul h.hM)).top ((h2.mul hl).add (h3.mul h.hM))

end InBox
end Datum
end
end HeunSpectralTrees.Finite.High
