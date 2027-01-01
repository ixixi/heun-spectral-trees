module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULLUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1c627311c68b78b1898c46c62345a28)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULLUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c4e63132e31363131a18d0990f03635c4197c5b1818d4e1630a0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULLU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULLULLUU row3_UULUUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULLL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨0,31250000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 5) (bits := 0x1c6228)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULLULLU row3_UULUUULLULLL

end HeunSpectralTrees.Finite.High.Generated
