module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLUULUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨93750000,125000000⟩,⟨687500000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e0d6a7106e7173887138b1898c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLUULUUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨93750000,125000000⟩,⟨687500000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c610e7173886c616308738b9c432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLUULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨687500000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULLUULUUU row0_ULUUUULLULLUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLUULUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨625000000,687500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6163086d6310630b18432c6236311a630b18439c5ce2190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLUULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULLUULUU row0_ULUUUULLULLUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLUULLU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨562500000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c563106c62631532c63631a6318131818c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLUULLL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨500000000,562500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c684e3631a2c71a631b18ad10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLUULL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULLUULLU row0_ULUUUULLULLUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULLUULU row0_ULUUUULLULLUULL

end HeunSpectralTrees.Finite.High.Generated
