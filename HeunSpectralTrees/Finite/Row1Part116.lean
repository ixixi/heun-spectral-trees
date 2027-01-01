module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLULLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e2c6063116e2630163435a0b4c6063116b83188b63031a0b9c41cc6205a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLLUUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨906250000,937500000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c684c620c60630263502d686b426b8d063435a13858c6816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLLUUUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨875000000,906250000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c604c620c6263102c60634263506318131a816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLLUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨875000000,937500000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULULLLLUUUU row1_ULUUUULUUUULULULLLLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLLUUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨875000000,937500000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c0e2702c627063138816c62706313816311318831c098c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLLUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULULLLLUUU row1_ULUUUULUUUULULULLLLUUL

end HeunSpectralTrees.Finite.High.Generated
