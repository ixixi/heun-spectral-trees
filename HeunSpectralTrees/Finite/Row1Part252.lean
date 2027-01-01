module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULULUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c614c61630a0c61630a6b18502c61630310a630b5ad0630b1853158c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULULULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,156250000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c4616c606216303180b4c61630b630b1185a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULULULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,156250000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c686d6286b18434e0630363431a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULULUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUULUULULULU row1_ULUUUULULUULUULULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨140625000,156250000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUULUULULUU row1_ULUUUULULUULUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULULLU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨625000000,687500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c614c6a0c6063022c560630b426303158116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULULLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨625000000,687500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e06c632e0630363194c5630b6319630b185b118c2ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨140625000,156250000⟩,⟨625000000,687500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUULUULULLU row1_ULUUUULULUULUULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨140625000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULUULUULULU row1_ULUUUULULUULUULULL

end HeunSpectralTrees.Finite.High.Generated
