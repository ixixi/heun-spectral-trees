module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLLLUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e02c7194e371a0e71a631b18d178cbc6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLLLUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2e14f71a0c7196318ca78be506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLLLU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULLLLLLUU row0_ULUUUULUUULLLLLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLLLLU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110e0631a71b8d1631b1a1318d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLLLLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c62631170318d31c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLLLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULLLLLLLU row0_ULUUUULUUULLLLLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULLLLLLU row0_ULUUUULUUULLLLLLL

end HeunSpectralTrees.Finite.High.Generated
