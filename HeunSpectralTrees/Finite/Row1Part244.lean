module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULULUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6e34f71a2c63631a631318990c6263136313189963131c09b1898e04c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULULUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c7363990c73639963189b98c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULULU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUULLLULULUU row1_ULUUUULUULLLULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULULLU : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c7a63d10c73639973189b9c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULULLL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4e22c6263190c636319631b18c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULULL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUULLLULULLU row1_ULUUUULUULLLULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUULLLULULU row1_ULUUUULUULLLULULL

end HeunSpectralTrees.Finite.High.Generated
