module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLUULUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c7034c63631a2c6303703181a631b18c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLUULUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c63631a2c636381a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLUULUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULLLUULUUU row0_ULUUUULUUULLLUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLUULUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ee34f7a2e3631a71b8d10e3631a71b8d1631b18d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLUULU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUULLLUULUU row0_ULUUUULUUULLLUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLUULLU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ee34c7a2e3631a7b8d10c63631a7b8d1631b18d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLUULLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c7a63d10f7a63d171b8d3dc6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLUULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUULLLUULLU row0_ULUUUULUUULLLUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLUUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULLLUULU row0_ULUUUULUUULLLUULL

end HeunSpectralTrees.Finite.High.Generated
