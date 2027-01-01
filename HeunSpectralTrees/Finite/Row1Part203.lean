module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULULUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e371a2e63110c63631a63185b188d163138dc6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULULUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ec4c463022e63110c63631a6b4318ad163138dc6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULULUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLULULUUU row1_ULUUUULUUULLULULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULULUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c622e10c627bd17886c63170863138dc68bc434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULLULULUU row1_ULUUUULUUULLULULUL

end HeunSpectralTrees.Finite.High.Generated
