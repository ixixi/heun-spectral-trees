module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUULUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e710e717138886e717138871388b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUULUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,109375000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e710e7163138886e71738886313188b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUULUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULLULLUULUUU row1_ULUUUULLULLUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUULUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c6163086c616308630b9c434d62862b1843630b1843185ce21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULLUULUU row1_ULUUUULLULLUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUULLU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c622c563086b18814d6310630b9c42631531898d4116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUULLL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c2c6863414c626b18427135a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULLUULLU row1_ULUUUULLULLUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULLUULU row1_ULUUUULLULLUULL

end HeunSpectralTrees.Finite.High.Generated
