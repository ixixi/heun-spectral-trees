module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUULLUU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c63631a2e07036303181a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUULLUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c634f631a2c63631a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUULLU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULLUULLUU row0_ULUUUULUUUULLUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUULLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6c634f7a2c63631a631b18d10c63631a631b18d1631b1c0d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUUULLUULLU row0_ULUUUULUUUULLUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLULUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨171875000,187500000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ef4c622f631a7bd10c7a63117b18d31e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLULUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨171875000,187500000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ac614c617b0a0c6271163d318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLULUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨171875000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULLULUUU row0_ULUUUULUUUULLULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLULUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨171875000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad4d62a0d6a6b1506c627116313188863138b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨171875000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULLULUU row0_ULUUUULUUUULLULUL

end HeunSpectralTrees.Finite.High.Generated
