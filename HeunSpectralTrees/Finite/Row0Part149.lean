module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLLUUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e710e717138886e717138886313188b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLLUUL : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e710e2711631318886e71631318886313188b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLLUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUULLLLLUUU row0_ULUUUULUULLLLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLLULU : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610e6173886e617388738b89c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLLULL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610e7173886e71738871388b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLLUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUULLLLLULU row0_ULUUUULUULLLLLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULLLLLUU row0_ULUUUULUULLLLLUL

end HeunSpectralTrees.Finite.High.Generated
