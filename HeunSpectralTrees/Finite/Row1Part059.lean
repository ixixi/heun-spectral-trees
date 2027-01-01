module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULULUULUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨144531250,148437500⟩,⟨937500000,968750000⟩,⟨968750000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c610e617b484c61630b630b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULULUULUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,144531250⟩,⟨937500000,968750000⟩,⟨968750000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c2c63710c63719630b18584c61630b630b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULULUULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,148437500⟩,⟨937500000,968750000⟩,⟨968750000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULULUUULULUULUU row1_ULUUUULUUUULULUUULULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULULUULL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,148437500⟩,⟨937500000,968750000⟩,⟨937500000,968750000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e610e371631bc84c61630b630b185a0c5628630b98426230b1858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULULUUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,148437500⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULUUULULUULU row1_ULUUUULUUUULULUUULULUULL

end HeunSpectralTrees.Finite.High.Generated
