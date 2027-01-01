module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUULLUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c42c6063016c616308738b58434c6371871bc1631b18c318dc60a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUULLUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2c637190e3719631b18c84c6171b887b8b18dc6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUULLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨687500000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLULUUULLUU row1_ULUUUULUUULLULUUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUULLLU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d686d68630b434e6163087b8b9c422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUULLLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c610c617b884c616308630b98422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUULLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨625000000,687500000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLULUUULLLU row1_ULUUUULUUULLULUUULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLULUUULLU row1_ULUUUULUUULLULUUULLL

end HeunSpectralTrees.Finite.High.Generated
