module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLULULU : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ec634c7a2c63631a71b18d10c63631a71b18d1631b18ad318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLULULL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4c622e3631a7b8d10e3631a7b8d1631b18d31898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLULUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUULULLULULU row1_ULUUUULUULULLULULL

end HeunSpectralTrees.Finite.High.Generated
