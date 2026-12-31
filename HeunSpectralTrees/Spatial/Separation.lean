module

public import HeunSpectralTrees.Spatial.Pair
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-! # A one-variable check for all ordered pairs of cutoffs

For x = 1−r/N and y = 1−v/N, let X and Y be the normalized tails at
r and v. Interpolation at z = yY uses the two bounds at r. Its remaining
term is absorbed by a single bound at v.
-/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Spatial

def peak (A q X Y : ℝ) := A*X + (A + (pairBound-2*A)*q)*Y

/-- Bounds before division by the square of the tail scale. -/
structure Envelope (A U g V d Y : ℝ) : Prop where
  total : Y ≤ U*d^2
  left : A*Y ≤ (A-g)*U*d^2 + (2*A-pairBound)*U*d
  right : (A-g*d)*Y ≤ V*d^2

variable {A U g V x y X Y : ℝ}

theorem Envelope.mono (h : Envelope A U g V x Y) (ha : 0 ≤ A)
    (hx : g*x ≤ A) (hxy : X ≤ Y) : Envelope A U g V x X :=
  ⟨hxy.trans h.total, (mul_le_mul_of_nonneg_left hxy ha).trans h.left,
   (mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hx)).trans h.right⟩

theorem Envelope.normalize (h : Envelope A U g V x X) (hx : 0 < x) :
    X/x^2 ≤ U ∧
    A*(X/x^2) - (2*A-pairBound)*U/x ≤ (A-g)*U ∧
    (A-g*x)*(X/x^2) ≤ V := by
  refine ⟨(div_le_iff₀ (sq_pos_of_pos hx)).mpr h.total, ?_, ?_⟩
  · field_simp
    linarith [h.left]
  · rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hx)]
    exact h.right

theorem peak_bound (ha : 0 ≤ A) (hu : 0 < U) (hx : 0 < x)
    (hy : 0 < y) (hy' : y ≤ 1) (hY : 0 ≤ Y)
    (h₁ : Envelope A U g V x X) (h₂ : Envelope A U g V y Y) :
    peak A (y/x) (X/x^2) (Y/y^2) ≤ A*U+V := by
  obtain ⟨hX,hL,_⟩ := h₁.normalize hx
  obtain ⟨hY',_,hR⟩ := h₂.normalize hy
  have hz : 0 ≤ y*(Y/y^2) := by positivity
  have hz' : y*(Y/y^2) ≤ U :=
    (mul_le_of_le_one_left (by positivity) hy').trans hY'
  have h₀ := mul_le_mul_of_nonneg_left hX (mul_nonneg ha (sub_nonneg.mpr hz'))
  have h₃ := mul_le_mul_of_nonneg_left hL hz
  have h₄ := mul_le_mul_of_nonneg_left hR hu.le
  unfold peak
  apply le_of_mul_le_mul_left _ hu
  simp only [div_eq_mul_inv] at h₀ h₃ h₄ ⊢
  linear_combination h₀ + h₃ + h₄

theorem peak_mono {a q : ℝ} (ha : a ≤ A) (h : q^2*Y ≤ X) (hy : 0 ≤ Y) :
    peak a q X Y ≤ peak A q X Y := by
  have h₀ : 0 ≤ X+(1-2*q)*Y := by nlinarith [mul_nonneg (sq_nonneg (1-q)) hy]
  unfold peak
  linear_combination (X+(1-2*q)*Y)*ha

theorem peak_round (ha : 0 ≤ A) (hv : 0 ≤ V) (hx : 0 < x)
    (h₁ : Envelope A U g V x X) : A*(X/x^2) ≤ A*U+V :=
  (mul_le_mul_of_nonneg_left (h₁.normalize hx).1 ha).trans (le_add_of_nonneg_right hv)

end HeunSpectralTrees.Spatial
