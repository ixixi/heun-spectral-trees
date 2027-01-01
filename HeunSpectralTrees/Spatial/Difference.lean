module

public import HeunSpectralTrees.Spatial.Certificate
public import HeunSpectralTrees.Spatial.Errors
public import HeunSpectralTrees.Spatial.Pair

@[expose] public section

/-! # The continuous two-interval bound from a one-variable residual -/

namespace HeunSpectralTrees.Spatial

open Set

noncomputable section

def distanceSq (x y : ℝ) := (x+y)*
  ((mean x-mean (x+y))/y+(mean y-mean (x+y))/x)

theorem mean_minus_poly {x s : ℝ} (hx : 0 ≤ x) (hxs : x ≤ s) (hs : s ≤ 1) :
    mean x-mean s ≤ poly0 x-poly0 s + (s-x)/1000 := by
  let f := fun t => mean t - poly0 t + t/1000
  have hd (t : ℝ) : HasDerivAt f (meanD t-poly1 t + 1/1000) t :=
    ((meanDeriv t).sub (poly0_deriv t)).add ((hasDerivAt_id' t).div_const _)
  have hm : MonotoneOn f (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => meanD t-poly1 t+1/1000)
      (convex_Icc _ _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).hasDerivWithinAt
    · intro t ht
      linarith only [(abs_le.mp (meanD_error (interior_subset ht))).1]
  have h := hm (show x ∈ Icc 0 1 from ⟨hx,hxs.trans hs⟩)
    (show s ∈ Icc 0 1 from ⟨hx.trans hxs,hs⟩) hxs
  unfold f at h
  linarith

theorem weighted_difference {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    t*(mean (s*t)-mean s) + (1-t)*(mean (s*(1-t))-mean s) ≤ pairBound*t*(1-t) := by
  have hv := sub_nonneg.mpr ht.2
  have hu : 1-t ≤ 1 := sub_le_self _ ht.1
  have h₁ := mean_minus_poly (mul_nonneg hs.1 ht.1) (mul_le_of_le_one_right hs.1 ht.2) hs.2
  have h₂ := mean_minus_poly (mul_nonneg hs.1 hv) (mul_le_of_le_one_right hs.1 hu) hs.2
  have h₃ := mul_le_mul_of_nonneg_right hs.2 (mul_nonneg ht.1 hv)
  unfold pairBound
  linarith only [difference_poly hs ht,mul_le_mul_of_nonneg_left h₁ ht.1,
    mul_le_mul_of_nonneg_left h₂ hv,h₃,mul_nonneg ht.1 hv]

theorem distance_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : x+y ≤ 1) :
    distanceSq x y ≤ pairBound := by
  have hp := add_pos hx hy
  have ht : x/(x+y) ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos hx hp).le,(div_le_one hp).mpr (by linarith)⟩
  have h := weighted_difference (s := x+y) ⟨hp.le,hs⟩ ht
  rw [show 1-x/(x+y) = y/(x+y) by field_simp; ring,
    mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne'] at h
  unfold distanceSq
  field_simp at h ⊢
  linarith only [h]

end
end HeunSpectralTrees.Spatial
