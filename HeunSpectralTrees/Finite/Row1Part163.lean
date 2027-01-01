module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLUULUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c626e263132c626313631318990e263436313189963435a0b5c1ce20584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLUULUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c616388b0c61630b630b898c0584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLUULU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULLLULLUULUU row1_ULUUUULUUUULLLULLUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLUULL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce2e37190f71971b18c84c636319631b1cc8631b18cb1c4d8c626426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLULLUULU row1_ULUUUULUUUULLLULLUULL

end HeunSpectralTrees.Finite.High.Generated
