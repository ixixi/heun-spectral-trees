module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULLLLUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,148437500⟩,⟨906250000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0d684c61631a0c606302631502d686b142630b1ad063035a13158c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULLLLUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,148437500⟩,⟨875000000,906250000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c604c6a0c6263102c6063426b18506381318816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULLLLU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,148437500⟩,⟨875000000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULUUULLLLUU row1_ULUUUULUUUULULUUULLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULLLLLU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,148437500⟩,⟨906250000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c6263132e070263117031a131c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULLLLLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,148437500⟩,⟨875000000,906250000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c626e732c6263813631318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULLLLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,148437500⟩,⟨875000000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULUUULLLLLU row1_ULUUUULUUUULULUUULLLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULLLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,148437500⟩,⟨875000000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUUULLLLU row1_ULUUUULUUUULULUUULLLLL

end HeunSpectralTrees.Finite.High.Generated
