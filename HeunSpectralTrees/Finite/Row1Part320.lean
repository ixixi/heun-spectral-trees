module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUULUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨117187500,125000000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e790c717b8c84e3711631b18c871b18cb18d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUULUUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨117187500,125000000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c6163084c617308630bdc4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUULUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨117187500,125000000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUULLUULUUU row1_ULUUUULLUUUUULLUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUULUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨117187500,125000000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0d6284d630862b18426c56308630b1842630b89c439c5c6c622130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨117187500,125000000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULLUULUU row1_ULUUUULLUUUUULLUULUL

end HeunSpectralTrees.Finite.High.Generated
