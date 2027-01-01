module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUULUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c630c632d636b5863038194d6b7358630381971389b1898c2c31a18d0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUULULUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨203125000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c634c61630a0c636319739b18c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUULULUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨187500000,203125000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4c622f7a7bd10f71a7bd1631b18d3dc6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUULULU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUUULUULULUU row0_ULUUUULUUULUULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUULULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22c6263110c6263197bd31e884d6b6b1d062b15b1858c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUULUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULUULULU row0_ULUUUULUUULUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUUULUULUU row0_ULUUUULUUULUULUL

end HeunSpectralTrees.Finite.High.Generated
