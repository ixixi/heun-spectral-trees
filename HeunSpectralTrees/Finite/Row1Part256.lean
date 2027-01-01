module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLLLUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614e3631a63138814c606301713839c0a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLLLUUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c614e7163504c606216303180a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLLLUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULULUULUULLLLUUU row1_ULUUUULULUULUULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLLLUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac610c6163084c617308730b89c426d686b18436b1843185cc21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLLLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUULUULLLLUU row1_ULUUUULULUULUULLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLLLLU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,140625000⟩,⟨625000000,687500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4d70a6c61630b2d70a70b1853630b1818594)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLLLLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,140625000⟩,⟨625000000,687500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d686d686b18434e0630363435a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLLLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,140625000⟩,⟨625000000,687500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUULUULLLLLU row1_ULUUUULULUULUULLLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,140625000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULUULUULLLLU row1_ULUUUULULUULUULLLLL

end HeunSpectralTrees.Finite.High.Generated
