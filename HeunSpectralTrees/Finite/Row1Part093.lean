module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLULUUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨132812500,140625000⟩,⟨906250000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c6173084c617308630bde426d686b18426b143158c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLULUUL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨132812500,140625000⟩,⟨906250000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c684c686b1426e0630263031a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLULUU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨906250000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUULLLULUUU row1_ULUUUULUUUULULUULLLULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLULUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨875000000,906250000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0e04e063426c62638132c686b1426b14358c2137031a131a18d0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLULU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨875000000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULUULLLULUU row1_ULUUUULUUUULULUULLLULUL

end HeunSpectralTrees.Finite.High.Generated
