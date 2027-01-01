module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUULULUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨136718750,140625000⟩,⟨937500000,968750000⟩,⟨906250000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec2d6b0d630b6b18584d630b630b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUULULUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,136718750⟩,⟨937500000,968750000⟩,⟨906250000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad6d6b0d630b6b18584d630b630b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUULULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨937500000,968750000⟩,⟨906250000,937500000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULULUULLUULULUU row1_ULUUUULUUUULULUULLUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUULULL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨937500000,968750000⟩,⟨875000000,906250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6c6b0d6b6b584c6b6b185a0c616308730b5ac2635b5ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUULUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨937500000,968750000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULUULLUULULU row1_ULUUUULUUUULULUULLUULULL

end HeunSpectralTrees.Finite.High.Generated
