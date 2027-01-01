module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUULUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c622c70b6385a2e3d10f1b18d16a3581b581c2d0d1718d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUULUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c622c63635a2e3110f1b8d170b581b185ac0d178dc6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLULUULUU row1_ULUUUULUUULLULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUULLUUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e2e10c62631163486c631163086313188b5c434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUULLUUUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c6171388b0c61638b638b1818c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUULLUUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLULUULLUUUU row1_ULUUUULUUULLULUULLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUULLUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6d630b0c70b6b18584d60630b436b03185a1a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUULLUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLULUULLUUU row1_ULUUUULUUULLULUULLUUL

end HeunSpectralTrees.Finite.High.Generated
