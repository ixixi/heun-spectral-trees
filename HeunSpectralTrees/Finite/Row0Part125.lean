module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLULUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6e34c6270318132e631b18d10c63631a638131818c099713188d8c46884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLULUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e63132e63d10c626313189973dc6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLULU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUULLLLULUU row0_ULUUUULUUULLLLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLULLUU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c63631a2c6270318136313818c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLULLUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c684c63631a2c636381a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLULLU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULLLLULLUU row0_ULUUUULUUULLLLULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLULLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e631370318110c6313703181173189b98c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUULLLLULLU row0_ULUUUULUUULLLLULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULLLLULU row0_ULUUUULUUULLLLULL

end HeunSpectralTrees.Finite.High.Generated
