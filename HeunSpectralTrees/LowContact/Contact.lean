module
public import HeunSpectralTrees.LowContact.TriplePieces
public import HeunSpectralTrees.LowContact.PieceFormula
public import HeunSpectralTrees.LowContact.After
import Mathlib.Tactic.Linarith

/-! # First contact, starting from the prescribed lengths and periods -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact

variable {X Y Z C : ℂ} {A B a b c d u x y : ℝ}

theorem prescribed_ratio {k : ℝ} {F : ℝ → ℂ} (hc : C ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (h₁ : prefixW k A B F=C*a)
    (h₂ : prefixW k A B F + tailW k A B c F=C*turn (d/k)*b) :
    Phase (ratio k A B c F) (d/k) := by
  rw [ratio,h₂,h₁,mul_assoc C,mul_div_mul_left _ _ hc,mul_comm (turn _),mul_div_right_comm,
    ← Complex.ofReal_div]
  exact phase_real_mul (div_pos hb ha)

theorem no_order_three_entry (hA : 0 < A) (hB : A < B)
    (hx : Phase X (-x)) (hz : Phase Z u) (hx₀ : 0 < x) (hx₁ : x < 1)
    (hu₀ : 0 < u) (hu₁ : u < 1) (hc : C ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (hs : |c| ≤ 1) (hd : |d| = 2)
    (h₁ : prefixW 3 A B (two 3 X Z)=C*a)
    (h₂ : prefixW 3 A B (two 3 X Z)+tailW 3 A B c (two 3 X Z)=C*turn (d/3)*b) :
    False :=
  no_contact_three hA hB hx hz hx₀ hx₁ hu₀ hu₁ hs hd (prescribed_ratio hc ha hb h₁ h₂)

theorem order_four_entry (hA : 0 < A) (hB : A < B)
    (hx : Phase X (-x)) (hy : Phase Y (-y)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1)
    (hxy : x ≤ y) (hy₂ : y < 2) (hc : C ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (h₁ : prefixW 4 A B (three 4 X Y Z)=C*a)
    (h₂ : prefixW 4 A B (three 4 X Y Z)+tailW 4 A B 1 (three 4 X Y Z)=Complex.I*C*b) :
    y < 1 ∧ x+y < 1 :=
  entry_four hA hB hx hy hz hx₀ hx₁ hu₀ hu₁ hxy hy₂
    (prescribed_ratio (d := 2) hc ha hb h₁ (by rw [turn_quarter,mul_comm C];exact h₂))

theorem new_period (h₁ : prefixW 4 A B (three 4 X Y Z)=C*a)
    (h₂ : prefixW 4 A B (three 4 X Y Z)+tailW 4 A B 1 (three 4 X Y Z)=Complex.I*C*b) :
    prefixW 4 A B (three 4 X Y Z)+tailW 4 A B (-1) (three 4 X Y Z) =
      C*(b+(1+Complex.I)*a) ∧
    tailW 4 A B (-1) (three 4 X Y Z) = C*(b+Complex.I*a) := by
  obtain ⟨h,h'⟩ := after h₁ (h₂.symm.trans (bypass_four _ _ _))
  exact ⟨h,by rwa [add_sub_cancel_left] at h'⟩

def ThreeArms (A B D c₁ c₂ c₃ : ℝ) (X Z P : ℂ) : Prop :=
  P=arm₁ A B D X Z ∨ P=arm₂ A B D c₁ X Z ∨ P=arm₃ A B D c₂ c₃ X Z

theorem arms_projection {D c₁ c₂ c₃ : ℝ} (hA : 0 < A) (hB : A < B) (hD : B < D)
    (hx : Phase X (-x)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1)
    (h₁ : |c₁| ≤ 1) (h₂ : |c₂| ≤ 1) (h₃ : |c₃| ≤ 2) :
    ∃ T : ℂ, ∀ P, ThreeArms A B D c₁ c₂ c₃ X Z P → 0 < (P*T).re := by
  obtain ⟨T,ha,hb,hc⟩ := triple_projection hA hB hD hx hz hx₀ hx₁ hu₀ hu₁ h₁ h₂ h₃
  exact ⟨T,by rintro P (rfl|rfl|rfl); exact ha; exact hb; exact hc⟩

theorem triple_before {D c₁ c₂ c₃ : ℝ} (hA : 0 < A) (hB : A < B) (hD : B < D)
    (hx : Phase X (-x)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1)
    (h₁ : |c₁| ≤ 1) (h₂ : |c₂| ≤ 1) (h₃ : |c₃| ≤ 2)
    (ha : 0 < a) (hb : 0 < b)
    (hp : ThreeArms A B D c₁ c₂ c₃ X Z (C*a))
    (hq : ThreeArms A B D c₁ c₂ c₃ X Z (-C*b)) : False := by
  obtain ⟨T,ht⟩ := arms_projection hA hB hD hx hz hx₀ hx₁ hu₀ hu₁ h₁ h₂ h₃
  exact no_opposite ha hb (ht _ hp) (ht _ hq)

theorem triple_after {D c₁ c₂ c₃ m n : ℝ} (hA : 0 < A) (hB : A < B) (hD : B < D)
    (hx : Phase X (-x)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1)
    (h₁ : |c₁| ≤ 1) (h₂ : |c₂| ≤ 1) (h₃ : |c₃| ≤ 2)
    (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hp : ThreeArms A B D c₁ c₂ c₃ X Z (-Complex.I*C*m))
    (hq : ThreeArms A B D c₁ c₂ c₃ X Z (-C*n))
    (hr : ThreeArms A B D c₁ c₂ c₃ X Z (C*(b+(1+Complex.I)*a))) : False := by
  obtain ⟨T,ht⟩ := arms_projection hA hB hD hx hz hx₀ hx₁ hu₀ hu₁ h₁ h₂ h₃
  exact no_exchanged_triple hm hn ha hb (ht _ hp) (ht _ hq) (ht _ hr)

end HeunSpectralTrees.LowContact
