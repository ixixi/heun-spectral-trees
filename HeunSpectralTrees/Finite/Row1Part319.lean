module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUUULLU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨109375000,117187500⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce32e63190e3631971b18c84c6363197131cc8631b18cb1adcc626426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUUULLL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨109375000,117187500⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c710c61738c84e6171b88871b88b18d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUUULL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,117187500⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUULLUUULLU row1_ULUUUULLUUUUULLUUULLL

end HeunSpectralTrees.Finite.High.Generated
