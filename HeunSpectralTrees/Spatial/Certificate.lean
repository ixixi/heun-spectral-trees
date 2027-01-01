module

public import HeunSpectralTrees.Spatial.Coefficients
public import HeunSpectralTrees.Spatial.AngularChecks

@[expose] public section

/-! # The two polynomial estimates on the entire unit square -/

namespace HeunSpectralTrees.Spatial

open Set

noncomputable section

def differenceCertificate (s t : ℝ) :=
  Poly.val test0 s*(t^0*(1-t)^13+t^13*(1-t)^0) +
  Poly.val test1 s*(t^1*(1-t)^12+t^12*(1-t)^1) +
  Poly.val test2 s*(t^2*(1-t)^11+t^11*(1-t)^2) +
  Poly.val test3 s*(t^3*(1-t)^10+t^10*(1-t)^3) +
  Poly.val test4 s*(t^4*(1-t)^9+t^9*(1-t)^4) +
  Poly.val test5 s*(t^5*(1-t)^8+t^8*(1-t)^5) +
  Poly.val test6 s*(t^6*(1-t)^7+t^7*(1-t)^6)

theorem difference_nonneg {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    0 ≤ differenceCertificate s t := by
  have ht₀ := ht.1
  have ht₁ := sub_nonneg.mpr ht.2
  have h0 := test0_nonneg hs
  have h1 := test1_nonneg hs
  have h2 := test2_nonneg hs
  have h3 := test3_nonneg hs
  have h4 := test4_nonneg hs
  have h5 := test5_nonneg hs
  have h6 := test6_nonneg hs
  unfold differenceCertificate
  positivity

set_option maxHeartbeats 4500000 in
theorem difference_identity (s t : ℝ) :
    differenceCertificate s t / scale * t * (1-t) =
      2322/1000*t*(1-t) + t*(poly0 s-poly0 (s*t)) +
        (1-t)*(poly0 s-poly0 (s*(1-t))) := by
  simp only [differenceCertificate,scale,test0,test1,test2,test3,test4,test5,test6,
    poly0,coef0,Poly.val]
  push_cast
  ring

theorem difference_poly {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    t*(poly0 (s*t)-poly0 s) + (1-t)*(poly0 (s*(1-t))-poly0 s) ≤
      2322/1000*t*(1-t) := by
  have h := mul_nonneg (mul_nonneg
    (div_nonneg (difference_nonneg hs ht) scale_pos'.le) ht.1) (sub_nonneg.mpr ht.2)
  rw [difference_identity] at h
  linarith only [h]

set_option maxHeartbeats 1000000 in
theorem curvature_poly {x : ℝ} (hx : x ∈ Icc 0 1) :
    1/40 ≤ poly2 x := by
  have he : poly2 x - 1/40 = Poly.val test7 x / scale := by
    simp only [poly2,coef2,Poly.val,test7,scale]
    push_cast
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (test7_nonneg hx) scale_pos'.le

end
end HeunSpectralTrees.Spatial
