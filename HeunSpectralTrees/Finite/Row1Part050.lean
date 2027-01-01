module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULLLLUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac610c617b884d62862b18422e706301631b8c3dc0a630310b9c18c0510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULLLLUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c6173084d686b18422c6063017b839c0a6303cb1818c0510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULLLLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULUULLLLUU row1_ULUUUULUUUULUULLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULLLLLU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨156250000,171875000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c4616c606216303180b4c61630b630b185a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULLLLLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨156250000,171875000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c686d686b1434e070363431a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULLLLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULUULLLLLU row1_ULUUUULUUUULUULLLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULLLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULUULLLLU row1_ULUUUULUUUULUULLLLL

end HeunSpectralTrees.Finite.High.Generated
