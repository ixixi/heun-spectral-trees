module

public import HeunSpectralTrees.Spatial.Check

/-! # Combining exact spatial checks with the row constants -/

@[expose] public section

namespace HeunSpectralTrees.Spatial

/-- The coefficient d is in thousandths. The target is four times the
row price, in units of 10⁻¹⁰. -/
def Parameters.within (p : Parameters) (k : ℕ) (d target : ℤ) : Bool :=
  let n := (k:ℤ)+1
  decide (2000*p.e = d*p.s ∧
    (300*n^3-986*n^2+500*n+2000)*p.s ≤ 150*n^3*p.A ∧
    10^10*((p.A*p.U + p.V*p.s)*(1000*(k:ℤ)^3) + 3691*p.s^2) ≤
      target*(1000*(k:ℤ)^3)*p.s^2)

def Certificate.row (k : ℕ) (d target : ℤ) (z : Certificate) : Bool :=
  z.ok k && z.params.within k d target

end HeunSpectralTrees.Spatial
