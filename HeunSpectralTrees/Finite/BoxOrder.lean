module

public import HeunSpectralTrees.Finite.BoxOps
public import HeunSpectralTrees.Finite.HighDomain

@[expose] public section

/-! # Cover of all integer orders and of the four-variable scalar domain -/

namespace HeunSpectralTrees.Finite.High

noncomputable section

def P (k : ℕ) : ℝ := ((k : ℝ)+1)/k
def invN (k : ℕ) : ℝ := 1/((k : ℝ)+1)

structure Domain (k : ℕ) (p z D v : ℝ) : Prop where
  hk : 5 ≤ k
  hp : 0 < p
  hp' : p ≤ P k
  hz : 0 < z
  hz' : z ≤ 1
  hD : 0 < D
  hD' : D ≤ 1
  hv : 0 < v
  hv' : v ≤ 1
  hρ : 0 ≤ 1-p+p*z

namespace Coefficients

open HeunSpectralTrees.Finite.High.Interval

def HasOrder (c : Coefficients) (k : ℕ) : Prop :=
  0 < c.first ∧ c.first ≤ k ∧ (c.last = 0 ∨ k ≤ c.last)

theorem cover_orders {k : ℕ} (hk : 5 ≤ k) : ∃ r : Fin 6, (constants r).HasOrder k := by
  by_cases h₁ : k = 5
  · exact ⟨0,by simp [HasOrder,constants,h₁]⟩
  by_cases h₂ : k ≤ 7
  · exact ⟨1,by simp [HasOrder,constants]; omega⟩
  by_cases h₃ : k ≤ 10
  · exact ⟨2,by simp [HasOrder,constants]; omega⟩
  by_cases h₄ : k ≤ 15
  · exact ⟨3,by simp [HasOrder,constants]; omega⟩
  by_cases h₅ : k ≤ 31
  · exact ⟨4,by simp [HasOrder,constants]; omega⟩
  exact ⟨5,by simp [HasOrder,constants]; omega⟩

theorem constants_bounds (r : Fin 6) :
    33/20 ≤ ((constants r).d : ℝ)/1000 ∧
    823 ≤ (constants r).U ∧ 0 ≤ (constants r).i ∧ 0 ≤ (constants r).j := by
  obtain ⟨r,hr⟩ := r
  interval_cases r <;> norm_num [constants]

private theorem order_mono {m k : ℕ} (hm : 0 < m) (h : m ≤ k) :
    P k ≤ P m ∧ High.invN k ≤ High.invN m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h' : (m:ℝ) ≤ k := by exact_mod_cast h
  have hk' := hm'.trans_le h'
  unfold P High.invN
  constructor
  · rw [div_le_div_iff₀ hk' hm']
    linarith
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)

private theorem order_rationals {k : ℕ} (hk : 0 < k) :
    (rational (k+1) k).Covers (P k) ∧ (rational 1 (k+1)).Covers (High.invN k) := by
  have h : 0 < (k : ℤ) := by exact_mod_cast hk
  constructor
  · simpa [P] using rational_covers (k+1) k h
  · simpa [High.invN] using rational_covers 1 (k+1) (by omega)

variable {k : ℕ} {c : Coefficients} {p z D v : ℝ}

theorem HasOrder.ranges (h : c.HasOrder k) :
    c.pRange.Covers (P k) ∧ c.invN.Covers (High.invN k) := by
  obtain ⟨hF,hFk,hL⟩ := h
  have hk := hF.trans_le hFk
  obtain ⟨ha,hb⟩ := order_rationals hF
  obtain ⟨hu,hv⟩ := order_mono hF hFk
  refine ⟨⟨?_,(mul_le_mul_of_nonneg_left hu scale_pos_real.le).trans ha.2⟩,
    ⟨?_,(mul_le_mul_of_nonneg_left hv scale_pos_real.le).trans hb.2⟩⟩
  · by_cases hl : c.last = 0
    · have hk' : (0:ℝ) < k := by exact_mod_cast hk
      have h1 : 1 ≤ P k := by unfold P; rw [le_div_iff₀ hk']; linarith
      simpa [pRange,hl] using mul_le_mul_of_nonneg_left h1 scale_pos_real.le
    · have hkl := hL.resolve_left hl
      have hlo := (order_rationals (hk.trans_le hkl)).1.1
      simpa [pRange,hl] using hlo.trans
        (mul_le_mul_of_nonneg_left (order_mono hk hkl).1 scale_pos_real.le)
  · by_cases hl : c.last = 0
    · have h0 : 0 ≤ High.invN k := by unfold High.invN; positivity
      simpa [invN,hl] using mul_nonneg scale_pos_real.le h0
    · have hkl := hL.resolve_left hl
      have hlo := (order_rationals (hk.trans_le hkl)).2.1
      simpa [invN,hl] using hlo.trans
        (mul_le_mul_of_nonneg_left (order_mono hk hkl).2 scale_pos_real.le)

theorem HasOrder.initial_covers (h : c.HasOrder k) (x : Domain k p z D v) :
    c.initial.Covers p z D v :=
  ⟨h.ranges.1.bound x.hp.le x.hp', unit_covers x.hz.le x.hz',
    unit_covers x.hD.le x.hD', unit_covers x.hv.le x.hv'⟩

end Coefficients
end
end HeunSpectralTrees.Finite.High
