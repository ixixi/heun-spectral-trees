module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLUULUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110e3631a71b18d1631b1a1318d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLUULUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c702638d1630318d38dc6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLUULU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULLLLUULUU row0_ULUUUULUULLLLUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLUULLU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c6263116318131c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLUULLL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4e22c6263110c626311631318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLUULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULLLLUULLU row0_ULUUUULUULLLLUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULLLLUULU row0_ULUUUULUULLLLUULL

end HeunSpectralTrees.Finite.High.Generated
