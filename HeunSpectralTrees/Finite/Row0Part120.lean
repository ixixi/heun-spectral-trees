module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLUUUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec634f7a2c63631a71b18d10c63631a71b18d1631b18d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLUUUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ef4c7a2f71a7bd10f71a7bd171b18d38dc6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLUUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUULLLUUUUU row0_ULUUUULUUULLLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLUUULU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622f7a63d10f7a63d171b18d3de884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLUUULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c622c6263110c7a63197bd31cc84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLUUUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUULLLUUULU row0_ULUUUULUUULLLUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLUUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULLLUUUU row0_ULUUUULUUULLLUUUL

end HeunSpectralTrees.Finite.High.Generated
