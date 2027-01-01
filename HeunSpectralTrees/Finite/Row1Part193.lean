module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULULUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨171875000,187500000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c604c7022c606342638116c63631a7b18d1631b18d318d8c68b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULULUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨171875000,187500000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac614c70263116c71a63116318d3188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULULU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨171875000,187500000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLUULULUU row1_ULUUUULUUULLUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULULLUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c616284c6063017303180a6d686b42630b1818c6532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULULLUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684d62862b18426c606342634358a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULULLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLUULULLUU row1_ULUUUULUUULLUULULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULULLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c604c6063426c70270318132c606b42630b185362318131858c2990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLUULULLU row1_ULUUUULUUULLUULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULLUULULU row1_ULUUUULUUULLUULULL

end HeunSpectralTrees.Finite.High.Generated
