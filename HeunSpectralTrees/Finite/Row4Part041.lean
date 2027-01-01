module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULLUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨31250000,62500000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c4c622d0d46a175a38d0a63185b588c2d170b1a886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULLUUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨31250000,62500000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc622c6162310a713188b18c2d16e1713188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULLUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULLULLUUU row4_UULUUULLULLUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULLUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨0,31250000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1e38d3f22d2142)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULLU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLULLUU row4_UULUUULLULLUL

end HeunSpectralTrees.Finite.High.Generated
