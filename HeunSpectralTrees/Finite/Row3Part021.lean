module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULLUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c634c6063022f62631bd10c462362311a6b43da1171bd318de886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULLUUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6e34c63631a2e63110e3687b0262311b188d16313d8886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULLUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULUUULLUUU row3_UULUUULUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULLULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ad0c602d6863014c6062171b10a0e68631b8c263035a11631b180b18d8c0506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULLULL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c44d68631a2c627b110c636871b42623181b1188d17b1318de886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULLUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULUUULLULU row3_UULUUULUUULLULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULLU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULUUULLUU row3_UULUUULUUULLUL

end HeunSpectralTrees.Finite.High.Generated
