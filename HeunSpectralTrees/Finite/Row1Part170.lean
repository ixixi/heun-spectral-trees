module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLULULUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨132812500,140625000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610c61713884c617308730b189c426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLULULUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,132812500⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e2710e271631318884e616313888631388b1e98c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLULULU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULLLLULULUU row1_ULUUUULUUUULLLLULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLULULL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c563084c56308630b98426c686b436b14358c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLULUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLLULULU row1_ULUUUULUUUULLLLULULL

end HeunSpectralTrees.Finite.High.Generated
