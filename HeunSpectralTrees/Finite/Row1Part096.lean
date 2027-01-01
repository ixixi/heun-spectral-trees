module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLUULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨128906250,132812500⟩,⟨875000000,906250000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6173884c617bca0e6173887bcbde427bcb18dc6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLUULL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,128906250⟩,⟨875000000,906250000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c610e7173884c617bca0f797bc871b8cb8dc6427bcb18d8c6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLUUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨875000000,906250000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULULUULLLLUULU row1_ULUUUULUUUULULUULLLLUULL

end HeunSpectralTrees.Finite.High.Generated
