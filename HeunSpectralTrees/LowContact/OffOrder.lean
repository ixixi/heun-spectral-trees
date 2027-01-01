module

public import HeunSpectralTrees.LowContact.OffSteps

@[expose] public section

/-! # One-sided comparison along two prefixes of the same ray -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i j : Fin (k+1)} {s t a : ℝ}

theorem falling_pair (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (ha : Ahead Q i j a) (hb : Ahead Q (i+1) j a) (hs : s ∈ core) (ht : t ∈ core)
    (he : cutRate Q i * s ≤ t) :
    bankAngle Q (i+1) j t ≤ bankAngle Q i j s := by
  rw [ha.forward hQ hs.1,hb.forward hQ ht.1,← rate_tip h,mul_div_assoc,← mul_assoc,
    ← Complex.ofReal_mul,mul_comm s]
  exact delta_dec (hb.direction.im_neg (by linarith [hb.2.1]) (by linarith [hb.1]))
    (mul_pos (rate_pos _ _) hs.1).le he

theorem rising_pair (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (ha : Ahead Q j i a) (hb : Ahead Q j (i+1) a) (hs : s ∈ core) (ht : t ∈ core)
    (he : t ≤ cutRate Q i * s) :
    bankAngle Q (i+1) j t ≤ bankAngle Q i j s := by
  rw [ha.backward hQ hs.1,hb.backward hQ ht.1,← rate_tip h,mul_div_assoc,← mul_assoc,
    ← Complex.ofReal_mul,mul_comm s]
  exact delta_inc (hb.reverse.im_pos hb.1 hb.2.1) ht.1.le he

end Broken
end HeunSpectralTrees.LowContact.Motion
