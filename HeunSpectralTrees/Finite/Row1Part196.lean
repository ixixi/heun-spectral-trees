module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUUUUUU : Verified 1 ⟨⟨1157552083,1166666667⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18e16c70b4e16b03630b581a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUUUUUL : Verified 1 ⟨⟨1148437500,1157552083⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac0c61686e168630b434c568630b843630b439858c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLULUUUUUUU row1_ULUUUULUUULLULUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUUUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2d606e16b034d606b436b035a1a2e371a631b1ad10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLULUUUUUU row1_ULUUUULUUULLULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUUULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac0d686d60630b434c61630b6b4315a1a2c63635a70b185b858c2d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUUULL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2d46e16a34c463036303581a2e371a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLULUUUULU row1_ULUUUULUUULLULUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLULUUUUU row1_ULUUUULUUULLULUUUUL

end HeunSpectralTrees.Finite.High.Generated
