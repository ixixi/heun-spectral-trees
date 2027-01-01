module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUULUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e6c7132c63036318194e2630363131a1963035a1b181ae0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUULUUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c6e32e37194e36319631b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUULUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUULUUULUUUU row1_ULUUUULLUUUUULUUULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUULUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨117187500,125000000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cf2e37190f71971b18c84c636319631b1c4c8631b18cb18c4d8c626426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUULUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨117187500,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULUUULUUU row1_ULUUUULLUUUUULUUULUUL

end HeunSpectralTrees.Finite.High.Generated
