module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUUUULUU : Verified 1 ⟨⟨1157552083,1166666667⟩,⟨140625000,148437500⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac0d602e6073016e2607130163134318980b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUUUULULUU : Verified 1 ⟨⟨1148437500,1157552083⟩,⟨140625000,148437500⟩,⟨968750000,1000000000⟩,⟨968750000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac56c61630b4c63631a0d6b62b15a6b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUUUULULUL : Verified 1 ⟨⟨1148437500,1157552083⟩,⟨140625000,148437500⟩,⟨968750000,1000000000⟩,⟨937500000,968750000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6d630b4d631a0c636b5a6b8d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUUUULULU : Verified 1 ⟨⟨1148437500,1157552083⟩,⟨140625000,148437500⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULUUUUULULUU row1_ULUUUULUUUULULUUUUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUUUULULL : Verified 1 ⟨⟨1148437500,1157552083⟩,⟨140625000,148437500⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c620c63631a63102c63635a6350631b18d31a816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUUUULUL : Verified 1 ⟨⟨1148437500,1157552083⟩,⟨140625000,148437500⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULUUUUULULU row1_ULUUUULUUUULULUUUUULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUUUULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,148437500⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUUUUULUU row1_ULUUUULUUUULULUUUUULUL

end HeunSpectralTrees.Finite.High.Generated
