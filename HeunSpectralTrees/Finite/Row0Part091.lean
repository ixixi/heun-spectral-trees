module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLULLUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c63631a2c6370381a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLULLUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634f631a2c636381a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLULLUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUUULLULLUUU row0_ULUUUULUUUULLULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLULLUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ee34c7a2c63631a7b18d10f631a63d1631b18d3d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLULLU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULLULLUU row0_ULUUUULUUUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLULLLU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4c622f631a63d10c7a6311631b18d31e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLULLLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨156250000,171875000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4e22c6263110c6271163d318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLULLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULLULLLU row0_ULUUUULUUUULLULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULLULLU row0_ULUUUULUUUULLULLL

end HeunSpectralTrees.Finite.High.Generated
