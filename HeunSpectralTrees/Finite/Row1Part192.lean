module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨171875000,187500000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c631a2c631a63d10c63631a630b18507b18d318c6816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULUUULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c606214c616230a2c61630a630b18510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULUUULL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac0d684c606b422c606b02630318110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULUUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLUULUUULU row1_ULUUUULUUULLUULUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,187500000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULLUULUUUU row1_ULUUUULUUULLUULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULUULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨171875000,187500000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c71a6310631318816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULUULL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x188c604c62a0c630263102c61630a62b1850623185318c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,187500000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULLUULUULU row1_ULUUUULUUULLUULUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLUULUUU row1_ULUUUULUUULLUULUUL

end HeunSpectralTrees.Finite.High.Generated
