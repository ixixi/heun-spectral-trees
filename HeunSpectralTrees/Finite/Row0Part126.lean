module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLLUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e34c7a2e371a71b8d10c63631a631b18d1631b1c0d318d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLLUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c71a63d10e3631a7b8d1631b18d38d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLLUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULLLLLUUU row0_ULUUUULUUULLLLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLLULU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c71a63d171b18d3dc6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLLULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4e22c6263110c62631163d318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLLUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULLLLLULU row0_ULUUUULUUULLLLLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULLLLLUU row0_ULUUUULUUULLLLLUL

end HeunSpectralTrees.Finite.High.Generated
