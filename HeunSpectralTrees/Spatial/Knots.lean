module

public import HeunSpectralTrees.Spatial.Denominator
public import HeunSpectralTrees.Spatial.Check

@[expose] public section

/-! # Exact interpretation of knots and their affine interpolants -/

namespace HeunSpectralTrees.Spatial

open HeunSpectralTrees.Finite.High

noncomputable section

variable {s : ℤ} {k : ℕ}

def Knot.pt (s : ℤ) (t : Knot) := (t.x:ℝ) / s

theorem Knot.bounds {t : Knot} (ht : t.ok k s) (hs : 0 < (s:ℝ)) :
    0 ≤ t.pt s ∧ t.pt s ≤ (k:ℝ)+1 := by
  simp only [Knot.ok, decide_eq_true_eq] at ht
  unfold pt
  constructor
  · exact div_nonneg (by exact_mod_cast ht.1) hs.le
  · rw [div_le_iff₀ hs]; exact_mod_cast ht.2.1

theorem Knot.tail {t : Knot} (ht : t.ok k s) :
    ((k:ℝ)+1)*t.d + t.x = ((k:ℝ)+1)*s := by
  simp only [Knot.ok, decide_eq_true_eq] at ht
  exact_mod_cast ht.2.2.1

theorem Knot.left (hk0 : 5 ≤ k) {t : Knot} (ht : t.ok k s) (hx : t.x ≤ s) :
    (t.h:ℝ) = t.x := by
  simp only [Knot.ok, decide_eq_true_eq] at ht
  rcases ht.2.2.2 with h|h
  · exact_mod_cast h.2
  · obtain ⟨h₁,h₂⟩ := h
    have he := le_antisymm hx h₁
    have hk : k ≠ 0 := by omega
    have hk' : (k:ℤ) ≠ 0 := by exact_mod_cast hk
    have hm : (k:ℤ)*t.h = k*t.x := by rw [he] at h₂ ⊢; linarith
    exact_mod_cast mul_left_cancel₀ hk' hm

theorem Knot.right {t : Knot} (ht : t.ok k s) (hx : s ≤ t.x) :
    (k:ℝ)*t.h+t.x = ((k:ℝ)+1)*s := by
  simp only [Knot.ok, decide_eq_true_eq] at ht
  rcases ht.2.2.2 with h|h
  · obtain ⟨h₁,h₂⟩ := h
    rw [h₂,le_antisymm h₁ hx]; ring
  · exact_mod_cast h.2

theorem tail_lin {t z : Knot} (ht : t.ok k s) (hz : z.ok k s)
    (hs : 0 < (s:ℝ)) {u v w : ℝ} (hw : u+v=1)
    (hx : lin t.x z.x u v = s*w) :
    tailScale k w = lin t.d z.d u v / s := by
  have h₁ := Knot.tail ht
  have h₂ := Knot.tail hz
  unfold tailScale invN
  unfold lin at hx ⊢
  field_simp
  linear_combination -u*h₁ - v*h₂ + hx - ((k:ℝ)+1)*s*hw

theorem tent_lin {t z : Knot} (ht : t.ok k s) (hz : z.ok k s)
    (hk : 5 ≤ k) (hs : 0 < (s:ℝ)) (hbranch : z.x ≤ s ∨ s ≤ t.x)
    {u v w : ℝ} (hw : u+v=1) (hx : lin t.x z.x u v = s*w)
    (hwt : t.pt s ≤ w) (hwz : w ≤ z.pt s) :
    tent k w = lin t.h z.h u v / s ∧
    min w 1 = lin (min t.x s) (min z.x s) u v / s := by
  unfold Knot.pt at hwt hwz
  have ho : t.x ≤ z.x := by
    exact_mod_cast (div_le_div_iff_of_pos_right hs).mp (hwt.trans hwz)
  rcases hbranch with h|h
  · have hl : w ≤ 1 := hwz.trans ((div_le_one hs).mpr (by exact_mod_cast h))
    rw [tent_left hk hl,min_eq_left hl,min_eq_left (Int.cast_le.mpr (ho.trans h)),min_eq_left (Int.cast_le.mpr h),
      Knot.left hk ht (ho.trans h), Knot.left hk hz h, hx, mul_div_cancel_left₀ _ hs.ne']
    exact ⟨rfl,rfl⟩
  · have hl : 1 ≤ w := le_trans ((one_le_div hs).mpr (by exact_mod_cast h)) hwt
    rw [tent_right hk hl,min_eq_right hl,min_eq_right (Int.cast_le.mpr h),min_eq_right (Int.cast_le.mpr (h.trans ho))]
    constructor
    · have hk' : (0:ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 5) hk)
      have h₁ := Knot.right ht h
      have h₂ := Knot.right hz (h.trans ho)
      unfold P tailScale invN lin
      unfold lin at hx
      field_simp
      linear_combination -u*h₁ - v*h₂ + hx - ((k:ℝ)+1)*s*hw
    · rw [eq_div_iff hs.ne']
      unfold lin
      linear_combination -(s:ℝ)*hw

end
end HeunSpectralTrees.Spatial
