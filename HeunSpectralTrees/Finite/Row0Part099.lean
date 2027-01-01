module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLLLUU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c563084d686b1422c61630863035a1a6b18431858c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLLLUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684c63631a2d686b1842631b58a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLLLU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUUULLLLLLUU row0_ULUUUULUUUULLLLLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLLLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c604f631a2c686b42631b18d10c686b42631b1a116b4358c2135a1ad0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULLLLLLU row0_ULUUUULUUUULLLLLLL

end HeunSpectralTrees.Finite.High.Generated
