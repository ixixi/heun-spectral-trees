module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLUUUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨128906250,132812500⟩,⟨906250000,937500000⟩,⟨968750000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e32c637190c636319635b18c84c636319631b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLUUUUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨128906250,132812500⟩,⟨906250000,937500000⟩,⟨937500000,968750000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ef2f790e371971b8c84e3719631b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLUUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨128906250,132812500⟩,⟨906250000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULUULLLLUUUUU row1_ULUUUULUUUULULUULLLLUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLUUULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,128906250⟩,⟨906250000,937500000⟩,⟨968750000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c632c6363190c71363196b89b1cc84f4631971a3188ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLUUULL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,128906250⟩,⟨906250000,937500000⟩,⟨937500000,968750000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ef2f790c636319631b18c84e3719631b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLUUUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,128906250⟩,⟨906250000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULUULLLLUUULU row1_ULUUUULUUUULULUULLLLUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨906250000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULULUULLLLUUUU row1_ULUUUULUUUULULUULLLLUUUL

end HeunSpectralTrees.Finite.High.Generated
