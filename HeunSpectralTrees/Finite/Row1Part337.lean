module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUUULUUUUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨117187500,125000000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1e63136313dc69a42)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUUULUUUUUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨117187500,125000000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce2e7110c62631171318884c6271171318886313188b189c6c634426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUUULUUUUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨117187500,125000000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUULUUULUUUUUU row1_ULUUUULLUULUUULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUUULUUUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,117187500⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c737389a428)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUUULUUUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULLUULUUULUUUUU row1_ULUUUULLUULUUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUUULUUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1f71a428c61710630b1842630b1c439c5cc6221371cd8e69082)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUUULUUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUULUUULUUUU row1_ULUUUULLUULUUULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUUULUULU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1f71a428c5710630b1883630b18839c5ce221a718dce69082)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUUULUULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨625000000,687500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1f71a28c606b436b43185c41a7dc69082)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUUULUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUULUUULUULU row1_ULUUUULLUULUUULUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUUULUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUULUUULUUU row1_ULUUUULLUULUUULUUL

end HeunSpectralTrees.Finite.High.Generated
