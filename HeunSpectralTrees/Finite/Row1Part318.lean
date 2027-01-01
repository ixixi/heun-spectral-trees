module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUUULUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨109375000,117187500⟩,⟨812500000,875000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e6c7132f19631318990e263137131899718cb1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUUULUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨109375000,117187500⟩,⟨812500000,875000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632e363990c636319631b18c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUUULUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨109375000,117187500⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUULLUUULUUU row1_ULUUUULLUUUUULLUUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUUULUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨109375000,117187500⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f2e37190f71971b18c84c636319631b18c8631b18cb18d8e6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUUULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,117187500⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUULLUUULUU row1_ULUUUULLUUUUULLUUULUL

end HeunSpectralTrees.Finite.High.Generated
