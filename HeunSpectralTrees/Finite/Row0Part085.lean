module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULUULUUU : Verified 0 ⟨⟨1171875000,1181250000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1f71a28e616310738b5c682738b5c683898c45cc622132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULUULUUL : Verified 0 ⟨⟨1162500000,1171875000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e20c7163104c7163107388bc426c616308630b9842630b9843985c4e2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULUULUU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULULUULUUU row0_ULUUUULUUUULULUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULUULULU : Verified 0 ⟨⟨1171875000,1181250000⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c6348c6170630b883630b18831858c41a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULUULULL : Verified 0 ⟨⟨1162500000,1171875000⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2d0e1706e170630b8834d62862b18426b18431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULUULUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULULUULULU row0_ULUUUULUUUULULUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULUULU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULULUULUU row0_ULUUUULUUUULULUULUL

end HeunSpectralTrees.Finite.High.Generated
