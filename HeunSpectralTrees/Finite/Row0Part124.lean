module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLUUUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04c6063026c70363181a2c60630263435a1370318131818d0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLUUUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c7034c63631a2c702630318136381b18c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLUUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULLLLUUUUU row0_ULUUUULUUULLLLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLUUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e34e371a2c626313631b18d10c62631371b18d16313189b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUULLLLUUUU row0_ULUUUULUUULLLLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLUULU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6c634e3631a2c63631a631b18d10c63631a631b18d1631b1c0d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLUULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622f71a7bd10f71a7b8d171b8d38dc6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLUUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUULLLLUULU row0_ULUUUULUUULLLLUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULLLLUUU row0_ULUUUULUUULLLLUUL

end HeunSpectralTrees.Finite.High.Generated
