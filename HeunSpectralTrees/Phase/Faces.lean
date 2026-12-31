module
public import HeunSpectralTrees.Phase.Polytope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The three two-dimensional faces used to bound a linear functional. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase

theorem support {x y X Y a b A B : ℝ} (hb : 0 < b) (hB : 0 ≤ B) (hs : a*B ≤ b*A)
    (hx : x ≤ X) (ht : a*x+b*y ≤ a*X+b*Y) : A*x+B*y ≤ A*X+B*Y := by
  apply (mul_le_mul_iff_right₀ hb).mp
  linarith only [mul_le_mul_of_nonneg_left ht hB,
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hx)]

/-- Here x and y are the two endpoint averages. The endpoint on the
right is +1, so x equals half the seam value plus one half. -/
theorem outer_face {x y a b A B K D : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hx' : x ≤ 1-a) (hy : b-1 ≤ y)
    (ht : y ≤ x) (ht' : x-1 ≤ y)
    (hl : -(a+b)*(1-(a+b)) ≤ a*x+b*y) (hu : a*x+b*y ≤ (a+b)*(1-(a+b)))
    (h0 : K ≤ D)
    (h1 : K+(A+B)*(1-(a+b)) ≤ D)
    (h2 : K+A*(1-a)+B*(1-a-(a+b)) ≤ D)
    (h3 : K+A*(a+2*b-1)+B*(b-1) ≤ D)
    (h4 : K+A*b+B*(b-1) ≤ D)
    (h5 : K+A*(1-a)+B*(-a) ≤ D)
    (h6 : K+B*(b-1) ≤ D ∨ K+B*(-((a+b)*(1-(a+b)))/b) ≤ D) :
    K+A*x+B*y ≤ D := by
  rcases le_total 0 B with hp|hn
  · rcases le_total (A+B) 0 with H|H
    · linarith only [h0, mul_nonpos_of_nonpos_of_nonneg H hx, mul_le_mul_of_nonneg_left ht hp]
    rcases le_total (a*B) (b*A) with h|h
    · have m := support (Y := 1-a-(a+b)) hb hp h hx' (y := y) (by linarith only [hu])
      linarith only [h2,m]
    · have m := support (x := y-x) (X := 0) (y := x) (Y := 1-(a+b))
        (a := b) (A := B) (add_pos ha hb) H (by linarith only [h])
        (sub_nonpos.mpr ht) (by linarith only [hu])
      linarith only [h1,m]
  · rcases le_total 0 (A+B) with H|H
    · linarith only [h5,mul_le_mul_of_nonneg_left hx' H, mul_le_mul_of_nonpos_left ht' hn]
    rcases le_total 0 A with hA|hA
    · linarith only [h4,mul_le_mul_of_nonpos_left hy H,mul_le_mul_of_nonneg_left ht' hA]
    rcases le_total (a*B) (b*A) with h|h
    · have m := support (x := -y) (X := -(b-1)) (y := -x) (Y := -(a+2*b-1))
        (a := b) (A := -B) ha (neg_nonneg.mpr hA) (by linarith only [h]) (neg_le_neg hy)
        (by linarith only [hl])
      linarith only [h3,m]
    rcases h6 with hi|hi
    · linarith only [hi,mul_nonpos_of_nonpos_of_nonneg hA hx,mul_le_mul_of_nonpos_left hy hn]
    · have m := support (x := -x) (X := 0) (y := -y) (Y := (a+b)*(1-(a+b))/b)
        (a := a) (A := -A) hb (neg_nonneg.mpr hn) (by linarith only [h]) (neg_nonpos.mpr hx)
        (by rw [mul_div_cancel₀ _ hb.ne']; linarith only [hl])
      rw [neg_div] at hi
      linarith only [hi,m]

/-- The seam is +1, so the two endpoint averages are nonnegative. -/
theorem seam_face {x y a b A B K D : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hx' : x ≤ 1-a) (hy : 0 ≤ y) (hy' : y ≤ 1-b)
    (hu : a*x+b*y ≤ (a+b)*(1-(a+b))) (h0 : K ≤ D)
    (h1 : K+A*(1-a) ≤ D) (h2 : K+A*(1-a)+B*(1-(a+b)-a) ≤ D)
    (h3 : K+B*(1-b) ≤ D ∧ K+A*(1-(a+b)-b)+B*(1-b) ≤ D ∨
      K+B*((a+b)*(1-(a+b))/b) ≤ D) : K+A*x+B*y ≤ D := by
  rcases le_total B 0 with hn|hp
  · rcases le_total A 0 with ht|ht
    · linarith only [h0,mul_nonpos_of_nonpos_of_nonneg ht hx,mul_nonpos_of_nonpos_of_nonneg hn hy]
    · linarith only [h1,mul_le_mul_of_nonneg_left hx' ht,mul_nonpos_of_nonpos_of_nonneg hn hy]
  rcases le_total (a*B) (b*A) with h|h
  · have m := support (Y := 1-(a+b)-a) hb hp h hx' (y := y) (by linarith only [hu])
    linarith only [m,h2]
  rcases h3 with ⟨hi,hj⟩|hi
  · rcases le_total A 0 with hn|hm
    · linarith only [hi,mul_nonpos_of_nonpos_of_nonneg hn hx,mul_le_mul_of_nonneg_left hy' hp]
    · have m := support (a := b) (A := B) (Y := 1-(a+b)-b) ha hm h hy' (y := x)
        (by linarith only [hu])
      linarith only [m,hj]
  · have m := support (x := -x) (X := 0) (y := y) (Y := (a+b)*(1-(a+b))/b)
      (a := -a) (A := -A) hb hp (by linarith only [h]) (neg_nonpos.mpr hx)
      (by rw [mul_div_cancel₀ _ hb.ne']; linarith only [hu])
    linarith only [m,hi]

end HeunSpectralTrees.Phase
