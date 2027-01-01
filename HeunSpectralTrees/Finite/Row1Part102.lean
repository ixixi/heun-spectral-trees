module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULUUULUU : Verified 1 ⟨⟨1157552083,1166666667⟩,⟨140625000,148437500⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c46216c462162310b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULUUULUL : Verified 1 ⟨⟨1148437500,1157552083⟩,⟨140625000,148437500⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c0c62682c6a706353816c62706353816b8d3883dc698c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULUUULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,148437500⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULULUUULUU row1_ULUUUULUUUULULULUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULUUULL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,148437500⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae2e10e60713016e716308631303189a0b4c616b036b03581a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULUUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,148437500⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULULUUULU row1_ULUUUULUUUULULULUUULL

end HeunSpectralTrees.Finite.High.Generated
