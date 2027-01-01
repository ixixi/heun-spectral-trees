module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLUUUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c63631a2c703703181a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLUUUUUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c634c63631a2c63631a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLUUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUULULLUUUUUU row0_ULUUUULUULULLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLUUUUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c634c7a2c63631a71b18d10c63631a7b18d1631b18d318d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULULLUUUUU row0_ULUUUULUULULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLUUULU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e34c622e3631a7b8d10e3631a63d1631b18d3d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLUUULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c7a63110c6263116318d318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLUUUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULULLUUULU row0_ULUUUULUULULLUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULULLUUUU row0_ULUUUULUULULLUUUL

end HeunSpectralTrees.Finite.High.Generated
