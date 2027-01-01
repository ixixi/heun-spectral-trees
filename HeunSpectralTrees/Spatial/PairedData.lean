module

public import HeunSpectralTrees.Spatial.Certificate

@[expose] public section

/-! # Binomial formulas for the scaled coefficients in the angular bound -/

namespace HeunSpectralTrees.Spatial

def scaleZ : ℤ := 37834979593753814697265625000000000000000000000000

theorem scaleZ_value : (scaleZ : ℝ) = scale := by norm_num [scale,scaleZ]

/-- Scaled by the common positive denominator 1250^14 · 12!. -/
def centeredCoefficient (i : ℕ) : ℤ :=
  -2*(-2:ℤ)^i * ((List.range 7).map (fun m =>
    (-1:ℤ)^m * 3927^(2*m+2) * 1250^(12-2*m) *
    ↑(479001600/(2*m).factorial) * ↑((2*m+1).choose i))).sum

set_option maxHeartbeats 1200000 in
theorem coefficient_list :
    coef0 = 2*scaleZ :: (List.range 14).map (fun i =>
      (-2*scaleZ*centeredCoefficient i) /
      ((1250:ℤ)^14*479001600*(i+1)*(i+2)*(i+3))) ∧
    (List.range 14).all (fun i => decide (
      coef0[i+1]?.getD 0 * ((1250:ℤ)^14*479001600*(i+1)*(i+2)*(i+3)) =
        -2*scaleZ*centeredCoefficient i)) = true := by decide +kernel

def pairWeight (i j : ℕ) : ℤ :=
  ↑((List.range j).map (fun m =>
    (if m ≤ i then (13-m).choose (i-m) else 0) + (13-m).choose i)).sum

def binomialData (i : ℕ) : List ℤ :=
  (2322*scaleZ/1000*↑(Nat.choose 13 i)) ::
    (List.range 14).map (fun n => coef0[n+1]?.getD 0 * pairWeight i (n+1))

set_option maxHeartbeats 2500000 in
theorem all_pairs :
    (List.range 14).map binomialData =
      [test0,test1,test2,test3,test4,test5,test6,test6,test5,test4,test3,test2,test1,test0] := by
  decide +kernel

end HeunSpectralTrees.Spatial
