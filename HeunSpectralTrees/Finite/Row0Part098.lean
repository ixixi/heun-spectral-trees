module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLULU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c634f631a2c63631a631b18d10c63631a631b18d1631b18ad318d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4c622e3631a638d10f631a6311631b18d3d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULLLLULU row0_ULUUUULUUUULLLLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLLUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e26e26234c61630863435a1a2c7271311b11ac0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLLUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c5718631b18c22c62631b18c4d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLLUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUUULLLLLUUU row0_ULUUUULUUUULLLLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLLUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ec632e36b414e319718ca0c63631a6b143158c211631318d8e26886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLLU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULLLLLUU row0_ULUUUULUUUULLLLLUL

end HeunSpectralTrees.Finite.High.Generated
