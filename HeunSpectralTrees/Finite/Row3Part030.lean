module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULULLUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c2c6063014c6061630310a0c60616b43180a63030b58188506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULULLUULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c630e702c6378630b1414d46b4171b580a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULULLUULL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ad0d682d686b414e363016318ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULULLUUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULULULLUULU row3_UULUUULULULLUULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULULLUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULULULLUUU row3_UULUUULULULLUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULULLULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610e261713084c563087130b898426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULULLULL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e22c627110d6863116a318084c6271163131888713883188b5818c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULULLUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULULULLULU row3_UULUUULULULLULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULULLU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULULULLUU row3_UULUUULULULLUL

end HeunSpectralTrees.Finite.High.Generated
