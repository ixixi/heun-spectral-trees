module

public import HeunSpectralTrees.Spatial.Coefficients
public import HeunSpectralTrees.Spatial.Approx

@[expose] public section

/-! # The two polynomial identities for weighted integrals -/

namespace HeunSpectralTrees.Spatial

open Set

noncomputable section

set_option maxHeartbeats 2500000 in
theorem poly_gen (x : ℝ) :
    6*poly1 x + 6*x*poly2 x + x^2*poly3 x = -2*appD x := by
  simp only [poly1,poly2,poly3,coef1,coef2,coef3,Poly.val,scale,appD,cos12,piHat]
  push_cast
  ring

set_option maxHeartbeats 2500000 in
theorem poly_gen' (x : ℝ) :
    12*poly2 x + 8*x*poly3 x + x^2*poly4 x = -2*appDD x := by
  simp only [poly2,poly3,poly4,coef2,coef3,coef4,Poly.val,scale,appDD,cos12,sin11,piHat]
  push_cast
  ring

end
end HeunSpectralTrees.Spatial
