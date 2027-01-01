module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUULLULU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2c616e1630b4c61630b630b1c45a0c61686388b843630b43898c458c21a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUULLULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c634c6b635a0e16b03630b581a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUULLUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLULUULLULU row1_ULUUUULUUULLULUULLULL

end HeunSpectralTrees.Finite.High.Generated
