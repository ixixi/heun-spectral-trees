module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLULUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c622c63631a2e3110f3d170b185b85a8d178dc6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLULUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c63631a2f110e3116b85b5c2d171c886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLULLULUU row1_ULUUUULUUULLULLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLULLUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac0c61686e160630b434d6862310b630b43185c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLULLUUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c2c616e16234c606b436b035a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLULLUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLULLULLUUU row1_ULUUUULUUULLULLULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLULLULU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2d630b0d70b6b18584c617388730b8dc4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLULLULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ac630c6163184d6308630b18422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLULLUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLULLULLULU row1_ULUUUULUUULLULLULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLULLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLULLULLUU row1_ULUUUULUUULLULLULLUL

end HeunSpectralTrees.Finite.High.Generated
