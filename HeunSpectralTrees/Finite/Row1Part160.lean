module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULUULUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ee2c6363190c63719639b18c84c617b88730b18dc6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULUULUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e3710e71631b8c84c616308630bdc422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULUULU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULLLULUULUU row1_ULUUUULUUUULLLULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULUULL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c563084c56308630b98426d686b18426b143158c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLULUULU row1_ULUUUULUUUULLLULUULL

end HeunSpectralTrees.Finite.High.Generated
