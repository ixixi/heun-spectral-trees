module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLUULUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce0e602c61630310b4c6063017b839c0a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLUULUUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6171b884c56308630b98422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLUULUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨687500000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLULLUULUUU row1_ULUUUULUUULLULLUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLUULUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c563084d686b18422c616308630b1842630b431858c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLUULU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLULLUULUU row1_ULUUUULUUULLULLUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLUULLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d63084c686b1422c606216303180a630b18188510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLUULLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c684c6063422d6862b426b035a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLUULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLULLUULLU row1_ULUUUULUUULLULLUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLULLUULU row1_ULUUUULUUULLULLUULL

end HeunSpectralTrees.Finite.High.Generated
