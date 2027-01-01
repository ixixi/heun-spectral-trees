module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULLULU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨312500000,375000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1aec5630e2562b63131b1c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULLULLU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,312500000⟩,⟨500000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c4c2c702610e06b42711630b1818531c0884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULLULLL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,312500000⟩,⟨500000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18e04c2c63427110c686b1426381162b143d858ec213818d0884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULLULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,312500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUUULLULLU row1_ULUUUUULLULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULLUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUUULLULU row1_ULUUUUULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULLLUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ae0610e0616b1438084e26162ba18506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULLLULU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1ac50c573084c63422c7070171318e839c40a630b1c1c0510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULLLULLU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ce20c702c56282c6263b18d07131e81738831c094)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULLLULLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ac610e61713884c606b1422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULLLULL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUUULLLULLU row1_ULUUUUULLLULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULLLUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUUULLLULU row1_ULUUUUULLLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULLLU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUUULLLUU row1_ULUUUUULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULLLL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18ec2e2636390c60703639631a1318a9ba18c84c63862b158c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULLL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUUULLLU row1_ULUUUUULLLL

end HeunSpectralTrees.Finite.High.Generated
