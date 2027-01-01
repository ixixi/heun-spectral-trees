module

public import HeunSpectralTrees.Finite.PhysicalSides

@[expose] public section

/-! # The closed grid and its complement of the real edge -/

namespace HeunSpectralTrees.Finite.Model

open Set Complex LowContact.Hull
open scoped Real

noncomputable section

variable {T z : ℂ}

theorem closed_iff (h : T.im ≠ 0) :
    z ∈ closure (W T) ↔ 0 ≤ ht T z ∧ ht T z ≤ 1 ∧ 0 ≤ pos T z := by
  have hc : Continuous (ht T) := by unfold ht; fun_prop
  have hc' : Continuous (pos T) := by unfold pos; fun_prop
  constructor
  · intro hz
    exact closure_minimal (s := W T) (t := {x | 0 ≤ ht T x} ∩ ({x | ht T x ≤ 1} ∩ {x | 0 ≤ pos T x})) (fun _ h' => ⟨h'.1.le,h'.2.1.le,h'.2.2.le⟩)
      ((isClosed_le continuous_const hc).inter
        ((isClosed_le hc continuous_const).inter (isClosed_le continuous_const hc'))) hz
  rintro ⟨ha,hb,hd⟩
  have he : grid T (pos T z) (ht T z) = z := by
    apply Complex.ext <;> simp [grid,pos,ht,div_mul_cancel₀ _ h]
  exact he ▸ grid_closed h hd ⟨ha,hb⟩

theorem drop_real (h : T.im ≠ 0) :
    closure (W T) ∩ {z | z.im ≠ 0} = closure (W T) ∩ {z | 0 < ht T z} := by
  ext z
  refine and_congr_right fun hz => ?_
  have he : ht T z ≠ 0 ↔ z.im ≠ 0 := by simp [ht,h]
  exact he.symm.trans (ne_iff_lt_or_gt.trans
    (or_iff_right (not_lt.mpr ((closed_iff h).mp hz).1)))

theorem side_convex (h : T.im ≠ 0) :
    Convex ℝ (closure (W T) ∩ {z | z.im ≠ 0}) := by
  rw [drop_real h]
  refine (convex_W T).closure.inter ?_
  intro x hx y hy a b ha hb he
  change 0 < ht T x at hx
  change 0 < ht T y at hy
  have hh : ht T (a • x + b • y) = a*ht T x+b*ht T y := by
    simp [ht,Complex.real_smul]; ring
  change 0 < ht T (a • x + b • y)
  rw [hh]
  rcases ha.eq_or_lt with e|e
  · rw [← e,zero_mul,zero_add]
    exact mul_pos (by linarith) hy
  exact add_pos_of_pos_of_nonneg (mul_pos e hx) (mul_nonneg hb hy.le)

theorem base_iff (h : T.im ≠ 0) (s : ℝ) : (s:ℂ) ∈ closure (W T) ↔ 0 ≤ s := by
  simp [closed_iff h,ht,pos]

theorem pos_im (h : 0 < T.im) (z : ℂ) :
    (1-z/T).im = pos T z * (T.im / normSq T) := by
  simp only [sub_im,one_im,div_im,pos,ht]
  field_simp
  ring

theorem upper_iff (h : 0 < T.im) :
    z ∈ W T ↔ 0 < z.im ∧ z.im < T.im ∧ 0 < (1-z/T).im := by
  have hp := div_pos h (normSq_pos.mpr (show T ≠ 0 from fun e => h.ne' (by rw [e,zero_im])))
  simp only [W,mem_ofPred_eq,pos_im h,mul_pos_iff_of_pos_right hp,ht,
    div_pos_iff_of_pos_right h,div_lt_one h]

theorem closed_upper_iff (h : 0 < T.im) :
    z ∈ closure (W T) ↔ 0 ≤ z.im ∧ z.im ≤ T.im ∧ 0 ≤ (1-z/T).im := by
  have hp := div_pos h (normSq_pos.mpr (show T ≠ 0 from fun e => h.ne' (by rw [e,zero_im])))
  simp only [closed_iff h.ne',pos_im h,mul_nonneg_iff_of_pos_right hp,ht,
    le_div_iff₀ h,zero_mul,div_le_one h]

end
end HeunSpectralTrees.Finite.Model
